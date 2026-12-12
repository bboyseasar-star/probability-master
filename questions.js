/* EX-PROB 場合の数と確率：標本空間のモデル → 問題文・図（樹形図・表）・正答・ヒント・解説 を同じ generatedParams から作る。
 * 標本空間は順序付きの組（タプル）で全列挙し、条件に合う場合の数を
 *   ① 直接の列挙 ② 起こらない場合を別の数え方（番号の読みかえ）で数えて全体からひく ③ テンプレートごとの別の数え方（二重ループ・公式）
 * の3つで照合する。順序なし（同時に取り出す・選ぶ）は、順序付きで数えて k! でわる。
 * 乱数は seed 付きの mulberry32（Math.random・eval・Function は使わない）。 */
(function () {
  'use strict';
  const COURSE_ID = 'probability';
  const RNG_VERSION = 'mulberry32-v1';
  const SCHEMA_VERSION = 2;
  const MAX_RETRY = 50;
  const TREE_MAX_LEAVES = 12;
  const COVERAGE_REQUIRED_GROUPS = ['prob.sample_space', 'prob.tree_table', 'prob.replace', 'prob.condition'];
  const COVERAGE_GROUP_MAP = {
    'prob.sample_space': ['prob.sample_space'],
    'prob.tree_table': ['prob.tree_table'],
    'prob.replace': ['prob.replace'],
    'prob.condition': ['prob.number_condition', 'prob.movement', 'prob.permutation', 'prob.complement', 'prob.transfer']
  };
  const TAG_GROUP = {};
  Object.keys(COVERAGE_GROUP_MAP).forEach(g => COVERAGE_GROUP_MAP[g].forEach(t => { TAG_GROUP[t] = g; }));
  const SLOT_DIFFICULTY = [1, 1, 2, 2, 2, 2, 3, 3, 3, 4];
  const EVIDENCE_YEARS = ['R02', 'R03', 'R04', 'R05', 'R06', 'R07', 'R08'];

  /* ---------- seed（共通仕様 §7：FNV-1a 32bit、UTF-8、長さ接頭辞付き） ---------- */
  function utf8Bytes(str) {
    const out = [];
    for (const ch of String(str)) {
      const c = ch.codePointAt(0);
      if (c < 0x80) out.push(c);
      else if (c < 0x800) out.push(0xC0 | (c >> 6), 0x80 | (c & 63));
      else if (c < 0x10000) out.push(0xE0 | (c >> 12), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63));
      else out.push(0xF0 | (c >> 18), 0x80 | ((c >> 12) & 63), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63));
    }
    return out;
  }
  function partString(v) {
    if (typeof v === 'number') {
      if (!Number.isInteger(v)) throw new Error('seed の要素は整数にする: ' + v);
      return String(v >>> 0); // 符号なし10進整数
    }
    return String(v);
  }
  function fnvParts(parts) {
    let h = 2166136261;
    for (const p of parts) {
      const body = utf8Bytes(partString(p));
      const bytes = utf8Bytes(body.length + ':').concat(body);
      for (const b of bytes) { h ^= b; h = Math.imul(h, 16777619) >>> 0; }
    }
    return h >>> 0;
  }
  function mulberry32(seed) { let a = seed >>> 0; return () => { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
  const int = (r, lo, hi) => lo + Math.floor(r() * (hi - lo + 1));
  const pick = (r, a) => a[Math.floor(r() * a.length)];
  function shuffle(r, arr) { const a = arr.slice(); for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(r() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; }
  function canonical(v) {
    if (Array.isArray(v)) return '[' + v.map(canonical).join(',') + ']';
    if (v && typeof v === 'object') return '{' + Object.keys(v).sort().map(k => JSON.stringify(k) + ':' + canonical(v[k])).join(',') + '}';
    return JSON.stringify(v);
  }

  /* ---------- 有理数 ---------- */
  function gcd(a, b) { a = Math.abs(a); b = Math.abs(b); while (b) { const t = a % b; a = b; b = t; } return a; }
  function frac(n, d) { if (d <= 0) throw new Error('分母が0以下'); const g = gcd(n, d) || 1; return { n: n / g, d: d / g }; }
  const fracLatex = f => (f.d === 1 ? String(f.n) : `\\frac{${f.n}}{${f.d}}`);
  const dfracLatex = f => (f.d === 1 ? String(f.n) : `\\dfrac{${f.n}}{${f.d}}`);
  const fact = k => (k <= 1 ? 1 : k * fact(k - 1));
  const C2 = k => k * (k - 1) / 2;

  /* ---------- 標本空間のモデル ----------
   * { pools: [[…], […]] }               … 1回ごとに別の集まり（さいころ2個・硬貨とさいころなど。独立）
   * { pool: […], trials, replace }       … 同じ集まりから trials 回取り出す（replace=false は戻さない）
   * ordered=false は「同時に取り出す・選ぶ」（順序付きで数えて trials! でわる）
   * 要素は { label, … }。label は図に出す短い名前。 */
  const DIE = [1, 2, 3, 4, 5, 6].map(n => ({ label: String(n), n }));
  const COIN = [{ label: '表', head: true }, { label: '裏', head: false }];
  const LETTERS = ['A', 'B', 'C', 'D', 'E', 'F'];
  function balls(a, b) {
    const out = [];
    for (let i = 1; i <= a; i++) out.push({ label: a === 1 ? '赤' : '赤' + i, red: true });
    for (let i = 1; i <= b; i++) out.push({ label: b === 1 ? '白' : '白' + i, red: false });
    return out;
  }
  const cards = n => Array.from({ length: n }, (_, i) => ({ label: String(i + 1), n: i + 1 }));
  const people = n => LETTERS.slice(0, n).map((label, i) => ({ label, i }));
  function lots(N, w) {
    const out = [];
    for (let i = 1; i <= w; i++) out.push({ label: '当' + i, win: true });
    for (let i = 1; i <= N - w; i++) out.push({ label: '外' + i, win: false });
    return out;
  }
  const poolAt = (m, k) => (m.pools ? m.pools[k] : m.pool);
  const noRepeat = m => !m.pools && !m.replace;
  const orderFactor = m => (m.ordered === false ? fact(m.trials) : 1);

  // ① 再帰で全列挙（順序付きの組。要素は各集まりの番号）
  function enumerate(m) {
    const out = [], cur = [], nr = noRepeat(m);
    (function rec(k) {
      if (k === m.trials) { out.push(cur.slice()); return; }
      const P = poolAt(m, k);
      for (let i = 0; i < P.length; i++) {
        if (nr && cur.includes(i)) continue;
        cur.push(i); rec(k + 1); cur.pop();
      }
    })(0);
    return out;
  }
  const valuesOf = (m, t) => t.map((i, k) => poolAt(m, k)[i]);
  function countEvent(m, pred) {
    const outs = enumerate(m);
    let fav = 0;
    for (const t of outs) if (pred(valuesOf(m, t), t)) fav++;
    const kf = orderFactor(m);
    return { total: outs.length / kf, fav: fav / kf, totalOrdered: outs.length, favOrdered: fav };
  }
  // ② 番号の読みかえ（0〜N-1 を各回の番号に直す）で全体と「起こらない」場合を数え、全体からひく
  function countByComplement(m, pred) {
    const sizes = Array.from({ length: m.trials }, (_, k) => poolAt(m, k).length);
    const N = sizes.reduce((a, b) => a * b, 1), nr = noRepeat(m);
    let total = 0, not = 0;
    for (let code = 0; code < N; code++) {
      const t = []; let c = code;
      for (let k = m.trials - 1; k >= 0; k--) { t[k] = c % sizes[k]; c = Math.floor(c / sizes[k]); }
      if (nr && new Set(t).size !== t.length) continue;
      total++;
      if (!pred(valuesOf(m, t), t)) not++;
    }
    const kf = orderFactor(m);
    return { total: total / kf, fav: (total - not) / kf };
  }

  /* ---------- 図（同じモデルから作る） ---------- */
  function figureKind(m) {
    if (m.figure) return m.figure;
    if (m.trials === 2) return 'table';
    return enumerate(m).length <= TREE_MAX_LEAVES ? 'tree' : 'list';
  }
  // events: [{ key, mark, pred }]。マスの印は、当てはまる事柄の mark をつないだもの
  function buildFigure(m, events, cell, opts) {
    opts = opts || {};
    const kind = figureKind(m);
    const markOf = vals => events.filter(e => e.mark && e.pred(vals)).map(e => e.mark).join('・');
    if (kind === 'table') {
      const R = poolAt(m, 0), Cc = poolAt(m, 1), nr = noRepeat(m), unordered = m.ordered === false;
      const cells = R.map((r, i) => Cc.map((c, j) => {
        const outcome = !(nr && i === j) && !(unordered && j <= i);
        if (!outcome) return { o: false, t: '', m: '' };
        const v = [r, c];
        return { o: true, t: cell ? String(cell(v)) : '', m: markOf(v) };
      }));
      return { kind, rowHead: m.rowHead || '1回目', colHead: m.colHead || '2回目', rows: R.map(x => x.label), cols: Cc.map(x => x.label), cells, caption: opts.caption || '', title: opts.title || '' };
    }
    if (kind === 'tree') {
      const leaves = enumerate(m).map(t => { const v = valuesOf(m, t); return { labels: v.map(x => x.label), m: markOf(v) }; });
      return { kind, levels: m.trials, leaves, heads: m.heads || [], title: opts.title || '樹形図', desc: opts.desc || '' };
    }
    // list：1回目ごとのまとまり
    const groups = [];
    for (const t of enumerate(m)) {
      const v = valuesOf(m, t), head = v[0].label;
      let g = groups.find(x => x.head === head);
      if (!g) { g = { head, items: [] }; groups.push(g); }
      g.items.push({ text: v.map(x => x.label).join(''), m: markOf(v) });
    }
    return { kind: 'list', groups, caption: opts.caption || '' };
  }
  function escXml(s) { return String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c])); }
  function markClass(mk) { return mk === 'A' ? 'mk-a' : mk === 'B' ? 'mk-b' : mk ? 'mk-o' : ''; }
  function renderTable(f, mode) {
    const show = i => mode === 'all' || (mode === 'first' && i === 0);
    let h = `<table class="prob-table">${f.caption ? `<caption>${escXml(f.caption)}</caption>` : ''}<thead><tr><th scope="col" class="corner"><span>${escXml(f.rowHead)}</span>＼<span>${escXml(f.colHead)}</span></th>`;
    h += f.cols.map(c => `<th scope="col">${escXml(c)}</th>`).join('') + '</tr></thead><tbody>';
    f.rows.forEach((r, i) => {
      h += `<tr${mode === 'first' && i === 0 ? ' class="row-first"' : ''}><th scope="row">${escXml(r)}</th>`;
      f.cells[i].forEach(c => {
        if (!c.o) { h += '<td class="na" aria-label="なし">—</td>'; return; }
        const mk = show(i) ? c.m : '';
        h += `<td class="${mk ? 'fav ' + markClass(mk) : ''}">${c.t ? `<span class="cv">${escXml(c.t)}</span>` : ''}${mk ? `<b class="mk">${escXml(mk)}</b>` : ''}</td>`;
      });
      h += '</tr>';
    });
    return h + '</tbody></table>';
  }
  function renderTree(f, mode, id) {
    const L = f.leaves.length, n = f.levels, DX = 84, X0 = 18, DY = 28, Y0 = 22;
    const lx = k => X0 + k * DX;
    const W = lx(n) + 34 + 17 * n + 30, H = Y0 + (L - 1) * DY + 22;
    const firstHead = f.leaves[0].labels[0];
    const inFirst = lf => lf.labels[0] === firstHead;
    const yOf = pref => { const ys = f.leaves.map((lf, i) => ({ lf, y: Y0 + i * DY })).filter(o => pref.every((p, k) => o.lf.labels[k] === p)).map(o => o.y); return ys.reduce((a, b) => a + b, 0) / ys.length; };
    let lines = '', texts = '';
    const seen = new Set();
    f.leaves.forEach(lf => {
      for (let k = 1; k <= n; k++) {
        const pref = lf.labels.slice(0, k), key = pref.join('|');
        if (seen.has(key)) continue;
        seen.add(key);
        const y = yOf(pref), py = yOf(pref.slice(0, k - 1)), px = lx(k - 1) + (k === 1 ? 4 : 14);
        const hl = mode === 'first' && pref[0] === firstHead ? ' hl' : '';
        lines += `<line class="ln${hl}" x1="${px}" y1="${py.toFixed(1)}" x2="${lx(k) - 14}" y2="${y.toFixed(1)}"/>`;
        texts += `<text class="lb${hl}" x="${lx(k)}" y="${(y + 6).toFixed(1)}" text-anchor="middle">${escXml(pref[k - 1])}</text>`;
      }
    });
    f.leaves.forEach((lf, i) => {
      const y = Y0 + i * DY, show = mode === 'all' || (mode === 'first' && inFirst(lf));
      texts += `<text class="lf" x="${lx(n) + 24}" y="${y + 6}">${escXml(lf.labels.join(''))}</text>`;
      if (show && lf.m) texts += `<text class="mk ${markClass(lf.m)}" x="${lx(n) + 34 + 17 * n}" y="${y + 6}">○</text>`;
    });
    const root = `<circle class="dot" cx="${X0}" cy="${yOf([]).toFixed(1)}" r="3.5"/>`;
    return `<svg class="fig tree" viewBox="0 0 ${W} ${H}" role="img" aria-labelledby="${id}-t ${id}-d"><title id="${id}-t">${escXml(f.title)}</title><desc id="${id}-d">${escXml(f.desc || `枝の先は全部で${L}通り`)}</desc>${lines}${root}${texts}</svg>`;
  }
  function renderList(f, mode) {
    const groups = mode === 'first' ? f.groups.slice(0, 1) : f.groups;
    const showMk = mode !== 'none';
    return `<div class="prob-list">${f.caption ? `<p class="pl-cap">${escXml(f.caption)}</p>` : ''}${groups.map(g => `<div class="pl-group"><b>${escXml(g.head)} から始まる場合</b><ul>${g.items.map(it => `<li${showMk && it.m ? ' class="fav"' : ''}>${escXml(it.text)}${showMk && it.m ? ' <b class="mk">○</b>' : ''}</li>`).join('')}</ul></div>`).join('')}</div>`;
  }
  // id を省いたときは、図の中身と mode から決める（同じ seed なら同じ HTML になるように）
  function renderFigure(f, mode, id) {
    if (!f) return '';
    const fid = id || ('pf' + fnvParts([canonical(f), mode]).toString(36));
    if (f.kind === 'table') return renderTable(f, mode);
    if (f.kind === 'tree') return renderTree(f, mode, fid);
    return renderList(f, mode);
  }
  const figBox = (f, mode, id) => `<div class="fig-box">${renderFigure(f, mode, id)}</div>`;
  // 正多角形の移動の図（ヒント1）
  function polygonSvg(sides, id) {
    const W = 220, H = 200, cx = 110, cy = 104, R = 70, start = sides === 4 ? 135 : 90;
    const pts = Array.from({ length: sides }, (_, k) => { const a = (start + k * 360 / sides) * Math.PI / 180; return { x: cx + R * Math.cos(a), y: cy - R * Math.sin(a), lx: cx + (R + 18) * Math.cos(a), ly: cy - (R + 18) * Math.sin(a) + 6 }; });
    const poly = pts.map(p => `${p.x.toFixed(1)},${p.y.toFixed(1)}`).join(' ');
    const labels = pts.map((p, k) => `<text class="lb" x="${p.lx.toFixed(1)}" y="${p.ly.toFixed(1)}" text-anchor="middle">${LETTERS[k]}</text>`).join('');
    const dots = pts.map(p => `<circle class="dot" cx="${p.x.toFixed(1)}" cy="${p.y.toFixed(1)}" r="3.5"/>`).join('');
    const p0 = pts[0];
    return `<div class="fig-box"><svg class="fig poly" viewBox="0 0 ${W} ${H}" role="img" aria-labelledby="${id}-t ${id}-d"><title id="${id}-t">正${sides === 4 ? '方形' : '五角形'}の頂点を進む点P</title><desc id="${id}-d">頂点は反時計回りに ${LETTERS.slice(0, sides).join('、')} の順。点Pははじめ頂点Aにある。</desc><polygon class="ln" points="${poly}"/>${dots}${labels}<circle class="ppt" cx="${p0.x.toFixed(1)}" cy="${p0.y.toFixed(1)}" r="7"/><text class="lb pp" x="${(p0.x + 16).toFixed(1)}" y="${(p0.y + 22).toFixed(1)}">P</text><text class="lb small" x="${cx}" y="${cy + 6}" text-anchor="middle">反時計回り ↺</text></svg></div>`;
  }

  /* ---------- 文の部品 ---------- */
  const M = s => `\\(${s}\\)`;
  const LIKELY = {
    dice: 'どの目が出ることも同様に確からしいものとします。',
    coin: 'どの硬貨も、表と裏のどちらが出ることも同様に確からしいものとします。',
    coinDie: '硬貨の表と裏、さいころのどの目が出ることも同様に確からしいものとします。',
    ball: 'どの玉が出ることも同様に確からしいものとします。',
    card: 'どのカードが出ることも同様に確からしいものとします。',
    lot: 'どのくじが出ることも同様に確からしいものとします。',
    person: 'どの人が選ばれることも同様に確からしいものとします。',
    gift: 'どのプレゼントが出ることも同様に確からしいものとします。'
  };
  const DICE2 = '大小2つのさいころを同時に投げます。';
  const AB_TEXT = `大きいさいころの出た目を ${M('a')}、小さいさいころの出た目を ${M('b')} とします。`;
  const diceModel = () => ({ pools: [DIE, DIE], trials: 2, replace: true, ordered: true, rowHead: '大', colHead: '小' });
  const dicePred = f => v => f(v[0].n, v[1].n);
  function diceCount(f) { let c = 0; for (let a = 1; a <= 6; a++) for (let b = 1; b <= 6; b++) if (f(a, b)) c++; return c; }
  function diceHalf(f) { let c = 0; for (let a = 1; a <= 6; a++) for (let b = a; b <= 6; b++) if (f(a, b)) c++; return c; }
  const coinNames = n => LETTERS.slice(0, n).join('、');
  // 確率の解説（ヒント3・誤答時の解説）
  function probSolution(total, fav, what, intro) {
    const f = frac(fav, total), raw = `\\dfrac{${fav}}{${total}}`;
    const eq = (f.n === fav && f.d === total) ? raw : `${raw}=${dfracLatex(f)}`;
    return `${intro || ''}起こりうる場合は全部で ${total} 通りで、どれが起こることも同様に確からしい。<br>そのうち、${what}のは ${fav} 通り。<br>確率は ${M(eq)}<br>答え：${M(dfracLatex(f))}`;
  }
  const firstRowText = (fig) => fig && fig.kind === 'table' ? `${fig.rowHead}が ${fig.rows[0]} の行` : '最初の枝';

  // 誤答の見立て：{ code, value（integer/rational は {n,d}、選ぶ答えは id）, message }
  const mk = (code, value, message) => ({ code, value, message });
  const fv = (n, d) => frac(n, d);

  /* ===== テンプレート =====
   * gen(r)   … generatedParams（JSON にできる値だけ）
   * event(p) … { model, events:[{ key, text, mark, pred }], cell }（問題文・図・正答・ヒントはここから作る）
   * alt(p)   … 条件に合う場合の数を、モデルを使わずに数える（二重ループ・公式）。events と同じ並び
   * build(p, X) … 文（X に total・fav・figure などが入っている） */
  const T = {};
  function def(t) { T[t.id] = t; return t; }

  /* --- Q1 全部で何通り --- */
  def({
    id: 's1-coins', tag: 'prob.sample_space', ask: 'count', safe: { n: 3 },
    gen: r => ({ n: pick(r, [2, 3]) }),
    event: p => ({ model: { pools: Array(p.n).fill(COIN), trials: p.n, replace: true, ordered: true, heads: LETTERS.slice(0, p.n) }, events: [{ key: 'all', mark: '○', pred: () => true }] }),
    alt: p => [2 ** p.n],
    build: (p, X) => ({
      prompt: `硬貨${coinNames(p.n)}の${p.n}枚を同時に投げます。表と裏の出方は、全部で何通りありますか。${LIKELY.coin}`,
      hint1: `硬貨1枚の出方は、表と裏の2通りです。硬貨Aの出方の1つ1つに対して、硬貨Bの出方が何通りずつあるかを考えよう。硬貨は区別して数えます。`,
      hint2: `樹形図で考えよう。まず、硬貨Aが表のときの枝（色のついた枝）をかいて、その先がいくつに分かれるかを見よう。` + figBox(X.figure, 'first'),
      solution: `樹形図の枝の先（右はし）の数を数えます。${M(`2\\times2${p.n === 3 ? '\\times2' : ''}=${X.total}`)}<br>答え：${X.total} 通り` + figBox(X.figure, 'all'),
      matchers: [mk('PROB-DENOMINATOR', p.n + 1, '表の枚数（0枚・1枚…）だけで数えていないかな。硬貨を区別すると、（表, 裏）と（裏, 表）は別の出方です。'), mk('PROB-OMISSION', 2 * p.n, '2＋2…と足すのではなく、Aの出方1つ1つにBの出方が2通りずつあるので、かけ算で数えよう。')],
      point: '1つ目の出方の1つ1つに、2つ目の出方が何通りずつあるかを考え、樹形図で数えよう。'
    })
  });
  def({
    id: 's1-dice', tag: 'prob.sample_space', ask: 'count', safe: { v: 'bs' },
    gen: r => ({ v: pick(r, ['bs', 'twice', 'coin']) }),
    event: p => {
      if (p.v === 'coin') return { model: { pools: [COIN, DIE], trials: 2, replace: true, ordered: true, rowHead: '硬貨', colHead: 'さいころ' }, events: [{ key: 'all', mark: '○', pred: () => true }], cell: v => v[0].label + v[1].label };
      const m = diceModel(); if (p.v === 'twice') { m.rowHead = '1回目'; m.colHead = '2回目'; }
      return { model: m, events: [{ key: 'all', mark: '○', pred: () => true }], cell: v => `${v[0].n},${v[1].n}` };
    },
    alt: p => [p.v === 'coin' ? 2 * 6 : 6 * 6],
    build: (p, X) => {
      const coin = p.v === 'coin';
      const prompt = coin ? `1枚の硬貨と1つのさいころを同時に投げます。硬貨の表と裏、さいころの目の出方は、全部で何通りありますか。${LIKELY.coinDie}`
        : p.v === 'twice' ? `1つのさいころを2回投げます。1回目と2回目の目の出方は、全部で何通りありますか。${LIKELY.dice}`
          : `${DICE2}目の出方は、全部で何通りありますか。${LIKELY.dice}`;
      const a = coin ? 2 : 6;
      return {
        prompt,
        hint1: coin ? '硬貨の出方の1つ1つに対して、さいころの目が何通りずつあるかを考えよう。' : `${p.v === 'twice' ? '1回目' : '大きいさいころ'}の目の1つ1つに対して、${p.v === 'twice' ? '2回目' : '小さいさいころ'}の目が何通りずつあるかを考えよう。`,
        hint2: `表をかこう。縦に${X.figure.rowHead}、横に${X.figure.colHead}を並べると、1つのマスが1つの出方です。まず${firstRowText(X.figure)}（色のついた行）を見よう。` + figBox(X.figure, 'first'),
        solution: `表のマスの数を数えます。${M(`${a}\\times6=${X.total}`)}<br>答え：${X.total} 通り` + figBox(X.figure, 'all'),
        matchers: coin ? [mk('PROB-OMISSION', 8, '2＋6 と足すのではなく、硬貨の出方1つ1つに、さいころの目が6通りずつあるので、かけ算で数えよう。')]
          : [mk('PROB-ORDER', 21, `${p.v === 'twice' ? '1回目と2回目' : '大と小'}を区別しないと21通りになるけれど、(1, 2) と (2, 1) は別の出方です。`), mk('PROB-OMISSION', 12, '6＋6 と足すのではなく、1つ目の目の1つ1つに、2つ目の目が6通りずつあるので、かけ算で数えよう。')],
        point: '2つのものを区別して、表のマスの数（かけ算）で数えよう。'
      };
    }
  });
  def({
    id: 's1-cards', tag: 'prob.sample_space', ask: 'count', safe: { n: 4 },
    gen: r => ({ n: int(r, 3, 5) }),
    event: p => ({ model: { pool: cards(p.n), trials: 2, replace: false, ordered: true, rowHead: '十の位', colHead: '一の位' }, events: [{ key: 'all', mark: '○', pred: () => true }], cell: v => 10 * v[0].n + v[1].n }),
    alt: p => [p.n * (p.n - 1)],
    build: (p, X) => ({
      prompt: `1から${p.n}までの数字を1つずつ書いた${p.n}枚のカードがあります。このカードをよくきって、1枚ずつ続けて2枚取り出し、1枚目を十の位、2枚目を一の位として2けたの整数をつくります。取り出したカードは戻しません。できる2けたの整数は、全部で何通りありますか。${LIKELY.card}`,
      hint1: `1枚目のカードは${p.n}通りです。取り出したカードは戻さないので、2枚目に出るカードは何枚の中から選ばれるかな。`,
      hint2: '表で考えよう。十の位と一の位に同じカードは使えないので、そのマスは「—」です。まず十の位が1の行（色のついた行）を見よう。' + figBox(X.figure, 'first'),
      solution: `十の位が ${p.n} 通り、そのそれぞれに一の位が ${p.n - 1} 通りずつあるので ${M(`${p.n}\\times${p.n - 1}=${X.total}`)}<br>答え：${X.total} 通り` + figBox(X.figure, 'all'),
      matchers: [mk('PROB-REPLACE', p.n * p.n, '取り出したカードは戻さないので、十の位と一の位に同じ数字は使えません。'), mk('PROB-ORDER', C2(p.n), '12 と 21 のように、カードの順番がちがうと別の整数になります。')],
      point: '戻さないときは、2枚目に出るカードが1枚少なくなることに気をつけよう。'
    })
  });

  /* --- Q2 樹形図・表を見て数える（問題の中に図を出す） --- */
  const COIN3_COND = {
    eq1: { text: '表がちょうど1枚出る', f: h => h === 1 },
    eq2: { text: '表がちょうど2枚出る', f: h => h === 2 },
    ge2: { text: '表が2枚以上出る', f: h => h >= 2 },
    le1: { text: '表が1枚以下になる', f: h => h <= 1 }
  };
  const headsOf = v => v.filter(x => x.head).length;
  def({
    id: 't2-coins', tag: 'prob.tree_table', ask: 'count', inQuestion: true, safe: { cond: 'eq2' },
    gen: r => ({ cond: pick(r, ['eq1', 'eq2', 'ge2', 'le1']) }),
    event: p => ({ model: { pools: [COIN, COIN, COIN], trials: 3, replace: true, ordered: true, heads: ['A', 'B', 'C'] }, events: [{ key: 'e', mark: '○', pred: v => COIN3_COND[p.cond].f(headsOf(v)) }] }),
    alt: p => { let c = 0; for (let h = 0; h <= 3; h++) if (COIN3_COND[p.cond].f(h)) c += [1, 3, 3, 1][h]; return [c]; },
    figOpts: () => ({ title: '硬貨A、B、Cの表と裏の出方の樹形図', desc: '左から硬貨A、B、Cの順に、表と裏に枝分かれする。枝の先は全部で8通り。' }),
    build: (p, X) => {
      const c = COIN3_COND[p.cond].text;
      const matchers = [];
      if (p.cond === 'eq1' || p.cond === 'eq2') matchers.push(mk('PROB-DENOMINATOR', 1, '表の枚数だけを見ると1通りに見えるけれど、どの硬貨が表かで別の出方になります。'));
      if (p.cond === 'ge2') matchers.push(mk('PROB-CONDITION', 3, '「2枚以上」には、3枚とも表の場合も入ります。'));
      if (p.cond === 'le1') matchers.push(mk('PROB-CONDITION', 3, '「1枚以下」には、表が0枚（3枚とも裏）の場合も入ります。'));
      return {
        prompt: `硬貨A、B、Cの3枚を同時に投げます。下の樹形図は、表と裏の出方をすべてかいたものです。${c}場合は、何通りありますか。${LIKELY.coin}`,
        hint1: '樹形図の右はしに並んだ1つ1つが、表と裏の出方です。それぞれの出方で、表が何枚あるかを数えよう。',
        hint2: `まず、硬貨Aが表の枝（図の色のついた枝）だけを見て、${c}出方に○をつけよう。そのあと、Aが裏の枝も同じように調べよう。`,
        solution: `樹形図の右はしで、${c}のは図の○の ${X.fav} 通り。<br>答え：${X.fav} 通り`,
        matchers, point: '樹形図の右はしの1つ1つを、条件に合うかどうか順に確かめよう。'
      };
    }
  });
  def({
    id: 't2-table', tag: 'prob.tree_table', ask: 'count', inQuestion: true, safe: { op: 'sum', k: 7 },
    gen: r => (r() < 0.6 ? { op: 'sum', k: int(r, 4, 10) } : { op: 'diff', k: int(r, 1, 3) }),
    event: p => {
      const f = p.op === 'sum' ? (a, b) => a + b === p.k : (a, b) => Math.abs(a - b) === p.k;
      return { model: diceModel(), events: [{ key: 'e', mark: '○', pred: dicePred(f) }], cell: v => (p.op === 'sum' ? v[0].n + v[1].n : Math.abs(v[0].n - v[1].n)), f };
    },
    alt: p => [p.op === 'sum' ? 6 - Math.abs(p.k - 7) : 2 * (6 - p.k)],
    figOpts: p => ({ caption: `マスの数は2つの目の${p.op === 'sum' ? '和' : '差'}` }),
    build: (p, X) => {
      const op = p.op === 'sum' ? '和' : '差';
      const half = p.op === 'sum' ? diceHalf(X.ev.f) : 6 - p.k;
      return {
        prompt: `${DICE2}下の表は、目の出方と、その2つの目の${op}をまとめたものです。${p.op === 'diff' ? '（差は、大きいほうの目から小さいほうの目をひいた数です。）' : ''}2つの目の${op}が${p.k}になる場合は、何通りありますか。${LIKELY.dice}`,
        hint1: `表の1つのマスが1つの出方です。マスの中の数が ${p.k} のところを探そう。`,
        hint2: `まず、大きいさいころが1の行（色のついた行）で、${op}が ${p.k} のマスに○をつけよう。そのあと、ほかの行も同じように調べよう。`,
        solution: `表で、${op}が ${p.k} のマスは○の ${X.fav} 通り。<br>答え：${X.fav} 通り`,
        matchers: [mk('PROB-OMISSION', half, '(1, 3) と (3, 1) のように、大小を入れかえた出方も別に数えよう。')],
        point: '表の1マスが1つの出方。条件に合うマスをもれなく数えよう。'
      };
    }
  });

  /* --- Q3 戻す・戻さない --- */
  const R3_BALLS = [[2, 2], [2, 3], [3, 1], [3, 2]];
  function ballModel(a, b, rep, ordered) { return { pool: balls(a, b), trials: 2, replace: rep, ordered: ordered !== false, rowHead: '1回目', colHead: '2回目' }; }
  def({
    id: 'r3-balls', tag: 'prob.replace', ask: 'prob', safe: { a: 2, b: 2, rep: false },
    gen: r => { const ab = pick(r, R3_BALLS); return { a: ab[0], b: ab[1], rep: r() < 0.5 }; },
    event: p => ({ model: ballModel(p.a, p.b, p.rep), events: [{ key: 'e', mark: '○', pred: v => v[0].red && v[1].red }] }),
    alt: p => [p.rep ? p.a * p.a : p.a * (p.a - 1)],
    build: (p, X) => {
      const n = p.a + p.b, swap = countEvent(ballModel(p.a, p.b, !p.rep), X.ev.events[0].pred);
      return {
        prompt: `袋の中に、赤玉が${p.a}個、白玉が${p.b}個入っています。この袋から玉を1個取り出して色を調べ、${p.rep ? 'それを袋に戻してから' : '取り出した玉は戻さずに'}、もう1個取り出します。2回とも赤玉が出る確率を求めなさい。${LIKELY.ball}`,
        hint1: `同じ色の玉も、赤1・赤2 のように区別して考えよう。1回目に取り出した玉を${p.rep ? '戻すので、2回目も袋の全部の玉から取り出します' : '戻さないので、2回目はその玉をのぞいた残りから取り出します'}。`,
        hint2: `表で考えよう。縦が1回目、横が2回目に取り出す玉です。${p.rep ? '' : '同じ玉を2回取り出すことはないので、そのマスは「—」です。'}まず1回目が ${X.figure.rows[0]} の行（色のついた行）で、2回とも赤玉になるマスに○をつけよう。` + figBox(X.figure, 'first'),
        solution: probSolution(X.total, X.fav, '2回とも赤玉になる', `赤1・赤2 のように同じ色の玉も区別して、表のマスで数えます。${p.rep ? '' : '戻さないので、同じ玉が2回出るマスはありません。'}<br>`) + figBox(X.figure, 'all'),
        matchers: [mk('PROB-REPLACE', fv(swap.fav, swap.total), `取り出した玉を${p.rep ? '戻す' : '戻さない'}ことを確かめよう。${p.rep ? '戻すので、2回目も全部の玉から取り出します。' : '戻さないので、2回目は1個少ない中から取り出します。'}`), mk('PROB-DENOMINATOR', fv(1, 4), '「赤赤・赤白・白赤・白白」の4つは同様に確からしくありません。同じ色の玉も赤1・赤2 のように区別して数えよう。')],
        point: `玉は1個ずつ区別し、${p.rep ? '戻すときは2回目も同じ個数から' : '戻さないときは2回目が1個少ない中から'}取り出すと考えよう。`
      };
    }
  });
  const CARD_COND = {
    even: { text: '偶数', f: x => x % 2 === 0 },
    odd: { text: '奇数', f: x => x % 2 === 1 },
    mult3: { text: '3の倍数', f: x => x % 3 === 0 },
    ge30: { text: '30以上', f: x => x >= 30 },
    ge40: { text: '40以上', f: x => x >= 40 }
  };
  function cardModel(n, rep) { return { pool: cards(n), trials: 2, replace: rep, ordered: true, rowHead: '十の位', colHead: '一の位' }; }
  def({
    id: 'r3-cards', tag: 'prob.replace', ask: 'prob', safe: { n: 4, rep: false, cond: 'even' },
    gen: r => { const n = pick(r, [4, 5]); return { n, rep: r() < 0.5, cond: pick(r, n === 5 ? ['even', 'odd', 'mult3', 'ge30', 'ge40'] : ['even', 'odd', 'mult3', 'ge30']) }; },
    event: p => ({ model: cardModel(p.n, p.rep), events: [{ key: 'e', mark: '○', pred: v => CARD_COND[p.cond].f(10 * v[0].n + v[1].n) }], cell: v => 10 * v[0].n + v[1].n }),
    alt: p => { let c = 0; for (let a = 1; a <= p.n; a++) for (let b = 1; b <= p.n; b++) if ((p.rep || a !== b) && CARD_COND[p.cond].f(10 * a + b)) c++; return [c]; },
    build: (p, X) => {
      const c = CARD_COND[p.cond].text, swap = countEvent(cardModel(p.n, !p.rep), X.ev.events[0].pred);
      return {
        prompt: `1から${p.n}までの数字を1つずつ書いた${p.n}枚のカードがあります。このカードをよくきって1枚取り出し、数字を見て${p.rep ? 'もとに戻してから' : 'そのカードは戻さずに'}、もう1枚取り出します。1枚目を十の位、2枚目を一の位として2けたの整数をつくるとき、その整数が${c}になる確率を求めなさい。${LIKELY.card}`,
        hint1: `取り出し方を、十の位と一の位の組で考えよう。1枚目のカードを${p.rep ? '戻すので、同じ数字が2回出ることもあります' : '戻さないので、十の位と一の位に同じ数字は使えません'}。`,
        hint2: `表で考えよう。${p.rep ? '' : '同じカードは2回出ないので、そのマスは「—」です。'}まず十の位が1の行（色のついた行）で、${c}になるマスに○をつけよう。` + figBox(X.figure, 'first'),
        solution: probSolution(X.total, X.fav, `${c}になる`) + figBox(X.figure, 'all'),
        matchers: [mk('PROB-REPLACE', fv(swap.fav, swap.total), `カードを${p.rep ? '戻す' : '戻さない'}ことを確かめよう。${p.rep ? '戻すので、11 のように同じ数字が2回出る整数もできます。' : '戻さないので、11 のように同じ数字が2回出る整数はできません。'}`)],
        point: '戻すか戻さないかで、全部の出方の数が変わることに気をつけよう。'
      };
    }
  });

  /* --- Q4 数の条件（さいころ2個） --- */
  function diceMatchers(f, opts) {
    opts = opts || {};
    const out = [];
    if (opts.sum) { let s = 0; for (let k = 2; k <= 12; k++) if (opts.sum(k)) s++; out.push(mk('PROB-DENOMINATOR', fv(s, 11), '和の 2〜12 の11通りは、同様に確からしくありません。大小2つのさいころの36通りの出方で考えよう。')); }
    if (opts.order !== false) { const h = diceHalf(f); out.push(mk('PROB-ORDER', fv(h, 21), '大小を区別しないと出方が21通りになるけれど、それでは同様に確からしくありません。(1, 2) と (2, 1) を別の出方として36通りで考えよう。')); out.push(mk('PROB-OMISSION', fv(h, 36), '(1, 2) と (2, 1) のように、大小を入れかえた出方も数えよう。')); }
    return out;
  }
  function diceProbBuild(promptCond, what, hint1, X, matchers, point) {
    return {
      prompt: `${DICE2}${promptCond}確率を求めなさい。${LIKELY.dice}`,
      hint1,
      hint2: `表で考えよう。縦が大きいさいころ、横が小さいさいころの目です。まず大きいさいころが1の行（色のついた行）で、${what}マスに○をつけよう。` + figBox(X.figure, 'first'),
      solution: probSolution(X.total, X.fav, what, '大小2つのさいころの目の出方を表で数えます。<br>') + figBox(X.figure, 'all'),
      matchers, point
    };
  }
  def({
    id: 'n4-summult', tag: 'prob.number_condition', ask: 'prob', safe: { m: 3 },
    gen: r => ({ m: pick(r, [3, 4, 5]) }),
    event: p => { const f = (a, b) => (a + b) % p.m === 0; return { model: diceModel(), events: [{ key: 'e', mark: '○', pred: dicePred(f) }], cell: v => v[0].n + v[1].n, f }; },
    alt: p => { let c = 0; for (let s = 2; s <= 12; s++) if (s % p.m === 0) c += 6 - Math.abs(s - 7); return [c]; },
    figOpts: () => ({ caption: 'マスの数は2つの目の和' }),
    build: (p, X) => diceProbBuild(`出た目の和が${p.m}の倍数になる`, `和が${p.m}の倍数になる`, `出た目の和は 2 から 12 までです。和が${p.m}の倍数になるのは、和がいくつのときかを先に考えよう。ただし、和の1つ1つが同じように出るわけではありません。`, X,
      diceMatchers(X.ev.f, { sum: s => s % p.m === 0 }), '和の値ではなく、(大, 小) の36通りの出方で数えよう。')
  });
  def({
    id: 'n4-product', tag: 'prob.number_condition', ask: 'prob', safe: { odd: true },
    gen: r => ({ odd: r() < 0.5 }),
    event: p => { const f = (a, b) => (a * b) % 2 === (p.odd ? 1 : 0); return { model: diceModel(), events: [{ key: 'e', mark: '○', pred: dicePred(f) }], cell: v => v[0].n * v[1].n, f }; },
    alt: p => [p.odd ? 3 * 3 : 36 - 9],
    figOpts: () => ({ caption: 'マスの数は2つの目の積' }),
    build: (p, X) => {
      const w = p.odd ? '奇数' : '偶数', ms = diceMatchers(X.ev.f);
      ms.push(mk('PROB-CONDITION', fv(36 - X.fav, 36), '奇数と偶数を取りちがえていないかな。求めたいのはどちらの確率かを確かめよう。'));
      return diceProbBuild(`出た目の積が${w}になる`, `積が${w}になる`, p.odd ? '2つの数の積が奇数になるのは、2つの数がどちらも奇数のときです。' : '2つの数の積が偶数になるのは、少なくとも一方が偶数のときです。', X, ms, '積の奇数・偶数は、それぞれの目が奇数か偶数かで決まります。');
    }
  });
  const isPrime = x => { if (x < 2) return false; for (let d = 2; d * d <= x; d++) if (x % d === 0) return false; return true; };
  const TWO_COND = {
    prime: { text: '素数', f: isPrime, hint: '素数は、1とその数自身のほかに約数がない数です（1は素数ではありません）。できる整数は 11 から 66 までの中にあります。' },
    mult3: { text: '3の倍数', f: x => x % 3 === 0, hint: '3の倍数は、各位の数の和が3の倍数になる数です。' },
    mult4: { text: '4の倍数', f: x => x % 4 === 0, hint: '4でわり切れるかどうかを、1つずつ確かめよう。' }
  };
  def({
    id: 'n4-twodigit', tag: 'prob.number_condition', ask: 'prob', safe: { cond: 'mult3' },
    gen: r => ({ cond: pick(r, ['prime', 'mult3', 'mult4']) }),
    event: p => { const f = (a, b) => TWO_COND[p.cond].f(10 * a + b); return { model: diceModel(), events: [{ key: 'e', mark: '○', pred: dicePred(f) }], cell: v => 10 * v[0].n + v[1].n, f }; },
    alt: p => { let c = 0; for (let x = 11; x <= 66; x++) if (x % 10 >= 1 && x % 10 <= 6 && TWO_COND[p.cond].f(x)) c++; return [c]; },
    figOpts: () => ({ caption: 'マスの数は、大きいさいころの目を十の位、小さいさいころの目を一の位とした整数' }),
    build: (p, X) => {
      const c = TWO_COND[p.cond].text;
      const out = diceProbBuild(`大きいさいころの出た目を十の位、小さいさいころの出た目を一の位として2けたの整数をつくるとき、その整数が${c}になる`, `整数が${c}になる`, TWO_COND[p.cond].hint, X, [], '2けたの整数を表にまとめて、条件に合うものをもれなく数えよう。');
      out.prompt = `${DICE2}大きいさいころの出た目を十の位、小さいさいころの出た目を一の位として2けたの整数をつくります。その整数が${c}になる確率を求めなさい。${LIKELY.dice}`;
      return out;
    }
  });

  /* --- Q5 移動・座標 --- */
  def({
    id: 'm5-polygon', tag: 'prob.movement', ask: 'prob', safe: { sides: 4, target: 0 },
    gen: r => { const sides = pick(r, [4, 5]); return { sides, target: int(r, 0, sides - 1) }; },
    event: p => { const f = (a, b) => (a + b) % p.sides === p.target; return { model: diceModel(), events: [{ key: 'e', mark: '○', pred: dicePred(f) }], cell: v => LETTERS[(v[0].n + v[1].n) % p.sides], f }; },
    alt: p => { let c = 0; for (let s = 2; s <= 12; s++) if (s % p.sides === p.target) c += 6 - Math.abs(s - 7); return [c]; },
    figOpts: () => ({ caption: 'マスの文字は、点Pが最後に止まる頂点' }),
    build: (p, X) => {
      const shape = p.sides === 4 ? '正方形ABCD' : '正五角形ABCDE', V = LETTERS[p.target];
      const order = LETTERS.slice(0, p.sides).join('→') + '→A→…';
      const off = diceCount((a, b) => (a + b - 2) % p.sides === p.target);
      let s11 = 0; for (let s = 2; s <= 12; s++) if (s % p.sides === p.target) s11++;
      return {
        prompt: `${shape}の頂点Aに点Pがあります。${DICE2}点Pは、まず大きいさいころの出た目の数だけ、頂点を ${order} の順に1つずつ進みます。続けて、止まった頂点から、小さいさいころの出た目の数だけ同じ向きに進みます。点Pが最後に頂点${V}に止まる確率を求めなさい。途中で通る頂点は考えません。${LIKELY.dice}`,
        hint1: `点Pは、2つの目の和だけ進むのと同じです。${p.sides}つ進むと頂点Aにもどることを使おう。` + polygonSvg(p.sides, 'poly' + p.sides + V),
        hint2: `表で考えよう。マスには、点Pが最後に止まる頂点を書きます。まず大きいさいころが1の行（色のついた行）で、頂点${V}のマスに○をつけよう。` + figBox(X.figure, 'first'),
        solution: probSolution(X.total, X.fav, `最後に頂点${V}に止まる`, `点Pは目の和だけ進み、${p.sides}つ進むごとにAにもどります。<br>`) + figBox(X.figure, 'all'),
        matchers: [mk('PROB-CONDITION', fv(off, 36), '移動の数え方を確かめよう。はじめにいる頂点は数えず、となりの頂点に移ったら1つ進んだと数えます。'), mk('PROB-DENOMINATOR', fv(s11, 11), '和の 2〜12 の11通りは、同様に確からしくありません。36通りの出方で考えよう。')],
        point: '目の和だけ進むこと、ひと回りでもとの頂点にもどることを使い、36通りの表で数えよう。'
      };
    }
  });
  const POINT_LINES = {
    yx: { latex: 'y=x', f: (a, b) => b === a, on: true, hint: '点Pが直線 \\(y=x\\) 上にあるのは、\\(b=a\\) のときです。' },
    y2x: { latex: 'y=2x', f: (a, b) => b === 2 * a, on: true, hint: '点Pが直線 \\(y=2x\\) 上にあるのは、\\(b=2a\\) のときです。' }
  };
  function pointLine(p) {
    if (POINT_LINES[p.line]) return POINT_LINES[p.line];
    if (p.line === 'sum') return { latex: `y=-x+${p.c}`, f: (a, b) => a + b === p.c, on: true, hint: `点Pが直線 \\(y=-x+${p.c}\\) 上にあるのは、\\(b=-a+${p.c}\\)、つまり \\(a+b=${p.c}\\) のときです。` };
    const rhs = p.c === 0 ? 'x' : p.c > 0 ? `x+${p.c}` : `x-${-p.c}`;
    const rhsA = p.c === 0 ? 'a' : p.c > 0 ? `a+${p.c}` : `a-${-p.c}`;
    return { latex: `y=${rhs}`, f: (a, b) => b < a + p.c, on: false, fLe: (a, b) => b <= a + p.c, hint: `点Pが直線 \\(y=${rhs}\\) より下側にあるのは、\\(b \\lt ${rhsA}\\) のときです。` };
  }
  def({
    id: 'm5-point', tag: 'prob.movement', ask: 'prob', safe: { line: 'yx', c: 0 },
    gen: r => { const k = pick(r, ['yx', 'y2x', 'sum', 'below']); return k === 'sum' ? { line: 'sum', c: int(r, 5, 9) } : k === 'below' ? { line: 'below', c: int(r, -1, 2) } : { line: k, c: 0 }; },
    event: p => { const L = pointLine(p); return { model: diceModel(), events: [{ key: 'e', mark: '○', pred: dicePred(L.f) }], f: L.f }; },
    alt: p => { const L = pointLine(p); let c = 0; for (let b = 1; b <= 6; b++) for (let a = 1; a <= 6; a++) if (L.f(a, b)) c++; return [c]; },
    figOpts: () => ({ caption: '縦が a（大きいさいころ）、横が b（小さいさいころ）' }),
    build: (p, X) => {
      const L = pointLine(p), where = L.on ? `直線 ${M(L.latex)} 上にある` : `直線 ${M(L.latex)} より下側にある`;
      const ms = [];
      if (!L.on) ms.push(mk('PROB-CONDITION', fv(diceCount(L.fLe), 36), '「より下側」には、直線上の点はふくみません。'));
      return {
        prompt: `${DICE2}${AB_TEXT}座標平面上の点 ${M('P(a,\\,b)')} が、${where}確率を求めなさい。${L.on ? '' : '直線上の点はふくみません。'}${LIKELY.dice}`,
        hint1: L.hint,
        hint2: `表で考えよう。縦が ${M('a')}、横が ${M('b')} です。まず ${M('a=1')} の行（色のついた行）で、条件に合うマスに○をつけよう。` + figBox(X.figure, 'first'),
        solution: probSolution(X.total, X.fav, `点Pが${where}`, `${L.hint}<br>`) + figBox(X.figure, 'all'),
        matchers: ms, point: '点の座標を式に入れて、成り立つ (a, b) の組をもれなく数えよう。'
      };
    }
  });

  /* --- Q6 並べ方・選び方・くじ --- */
  def({
    id: 'p6-choose', tag: 'prob.permutation', ask: 'mixed', safe: { n: 4, ask: 'count' },
    gen: r => ({ n: pick(r, [4, 5]), ask: pick(r, ['count', 'probA']) }),
    askOf: p => (p.ask === 'count' ? 'count' : 'prob'),
    event: p => ({ model: { pool: people(p.n), trials: 2, replace: false, ordered: false, rowHead: '1人目', colHead: '2人目' }, events: [{ key: 'e', mark: '○', pred: p.ask === 'count' ? () => true : v => v[0].label === 'A' || v[1].label === 'A' }] }),
    alt: p => [p.ask === 'count' ? C2(p.n) : p.n - 1],
    figOpts: () => ({ caption: '同じ組を2回数えないよう、右上半分のマスだけを使う' }),
    build: (p, X) => {
      const names = LETTERS.slice(0, p.n).join('、');
      const count = p.ask === 'count';
      return {
        prompt: count ? `${names}の${p.n}人の中から、代表を2人選びます。代表2人の選び方は、全部で何通りありますか。${LIKELY.person}`
          : `${names}の${p.n}人の中から、くじで代表を2人選びます。Aが代表に選ばれる確率を求めなさい。${LIKELY.person}`,
        hint1: '代表2人には順番がありません。たとえば (A, B) と (B, A) は同じ選び方です。',
        hint2: '表で考えよう。同じ組を2回数えないように、表の右上半分のマスだけを使います（同じ人どうしと左下半分は「—」）。まず1人目がAの行（色のついた行）を見よう。' + figBox(X.figure, 'first'),
        solution: (count ? `表の右上半分のマスを数えると ${X.total} 通り。<br>答え：${X.total} 通り` : probSolution(X.total, X.fav, 'Aが入っている', '2人の組を表の右上半分で数えます。<br>')) + figBox(X.figure, 'all'),
        matchers: count ? [mk('PROB-ORDER', p.n * (p.n - 1), '代表2人には順番がないので、(A, B) と (B, A) は同じ選び方です。並べ方と区別しよう。')]
          : [mk('PROB-CONDITION', fv(1, p.n), '代表は2人なので、Aが入る組は1つではありません。2人の組で数えよう。')],
        point: '選ぶだけ（順番なし）のときは、同じ組を2回数えないようにしよう。'
      };
    }
  });
  def({
    id: 'p6-officer', tag: 'prob.permutation', ask: 'mixed', safe: { n: 4, ask: 'count' },
    gen: r => ({ n: pick(r, [4, 5]), ask: pick(r, ['count', 'probAB']) }),
    askOf: p => (p.ask === 'count' ? 'count' : 'prob'),
    event: p => ({ model: { pool: people(p.n), trials: 2, replace: false, ordered: true, rowHead: '委員長', colHead: '副委員長' }, events: [{ key: 'e', mark: '○', pred: p.ask === 'count' ? () => true : v => v[0].label === 'A' && v[1].label === 'B' }] }),
    alt: p => [p.ask === 'count' ? p.n * (p.n - 1) : 1],
    build: (p, X) => {
      const names = LETTERS.slice(0, p.n).join('、'), count = p.ask === 'count';
      return {
        prompt: count ? `${names}の${p.n}人の中から、委員長と副委員長を1人ずつ選びます。選び方は、全部で何通りありますか。${LIKELY.person}`
          : `${names}の${p.n}人の中から、くじで委員長と副委員長を1人ずつ選びます。Aが委員長、Bが副委員長に選ばれる確率を求めなさい。${LIKELY.person}`,
        hint1: '委員長と副委員長は役割がちがうので、(委員長A, 副委員長B) と (委員長B, 副委員長A) は別の選び方です。',
        hint2: '表で考えよう。縦が委員長、横が副委員長です。同じ人が両方になることはないので、そのマスは「—」です。まず委員長がAの行（色のついた行）を見よう。' + figBox(X.figure, 'first'),
        solution: (count ? `委員長が ${p.n} 通り、そのそれぞれに副委員長が ${p.n - 1} 通りずつあるので ${M(`${p.n}\\times${p.n - 1}=${X.total}`)}<br>答え：${X.total} 通り` : probSolution(X.total, X.fav, 'Aが委員長、Bが副委員長になる')) + figBox(X.figure, 'all'),
        matchers: count ? [mk('PROB-ORDER', C2(p.n), '委員長と副委員長は役割がちがうので、AとBの入れかえは別の選び方です。')]
          : [mk('PROB-ORDER', fv(2, p.n * (p.n - 1)), '(委員長A, 副委員長B) と (委員長B, 副委員長A) は別の選び方です。')],
        point: '役割や順番があるときは、入れかえたものを別に数えよう。'
      };
    }
  });
  function lotModel(N, w, heads) { return { pool: lots(N, w), trials: 2, replace: false, ordered: true, rowHead: heads[0], colHead: heads[1] }; }
  const LOT_CAPTION = '当＝当たりくじ、外＝はずれくじ';
  def({
    id: 'p6-lottery', tag: 'prob.permutation', ask: 'prob', safe: { N: 5, w: 2 },
    gen: r => { const N = int(r, 4, 6); return { N, w: int(r, 1, Math.min(3, N - 1)) }; },
    event: p => ({ model: lotModel(p.N, p.w, ['A', 'B']), events: [{ key: 'e', mark: '○', pred: v => v[1].win }] }),
    alt: p => [p.w * (p.N - 1)],
    figOpts: () => ({ caption: LOT_CAPTION }),
    build: (p, X) => ({
      prompt: `${p.N}本のくじの中に、当たりくじが${p.w}本あります。このくじを、まずAが1本引き、引いたくじを戻さずに、続けてBが1本引きます。Bが当たりくじを引く確率を求めなさい。${LIKELY.lot}`,
      hint1: `当たりくじも区別して、当1・当2、はずれくじを外1・外2 のように考えよう。Aが当たる場合とはずれる場合の、両方があります。`,
      hint2: `表で考えよう。縦がAの引くくじ、横がBの引くくじです。同じくじは引けないので、そのマスは「—」です。まずAが ${X.figure.rows[0]} を引いた行（色のついた行）で、Bが当たるマスに○をつけよう。` + figBox(X.figure, 'first'),
      solution: probSolution(X.total, X.fav, 'Bが当たりくじを引く', '(Aのくじ, Bのくじ) の組を表で数えます。<br>') + figBox(X.figure, 'all'),
      matchers: [mk('PROB-CONDITION', fv(p.w - 1, p.N - 1), 'Aが当たった場合だけで考えていないかな。Aがはずれた場合も入れて数えよう。'), mk('PROB-REPLACE', fv(p.w, p.N - 1), 'Aが引いたくじの分だけ分母を1減らすのではなく、(Aのくじ, Bのくじ) の組で全部の場合を数えよう。')],
      point: 'くじを1本ずつ区別して、引く人の組で全部の場合を数えよう。'
    })
  });
  def({
    id: 'p6-gift', tag: 'prob.permutation', ask: 'mixed', safe: { ask: 'count' },
    gen: r => ({ ask: pick(r, ['count', 'prob']) }),
    askOf: p => (p.ask === 'count' ? 'count' : 'prob'),
    event: () => ({ model: { pool: people(4), trials: 4, replace: false, ordered: true, figure: 'list' }, events: [{ key: 'e', mark: '○', pred: v => v.every((x, k) => x.i !== k) }] }),
    alt: () => [9], // 4人の完全順列（モンモール数）：4!(1-1+1/2-1/6+1/24)=9
    figOpts: () => ({ caption: 'Aから順に、A・B・C・Dが受け取るプレゼントの持ち主を並べたもの（例：BADC は、AがBの、BがAの、CがDの、DがCのプレゼントを受け取る）' }),
    build: (p, X) => {
      const count = p.ask === 'count';
      const what = '4人とも自分以外の人のプレゼントを受け取る';
      return {
        prompt: `A、B、C、Dの4人が、それぞれプレゼントを1つずつ持ってきて、4つのプレゼントをくじで1人1つずつ受け取ります。${count ? `${what}受け取り方は、全部で何通りありますか。` : `${what}確率を求めなさい。`}${LIKELY.gift}`,
        hint1: 'Aから順に、だれのプレゼントを受け取るかを樹形図に書き出そう。Aは自分以外の B、C、D のどれかを受け取ります。',
        hint2: '最初の枝として、AがBのプレゼントを受け取る場合を書き出すと、次のようになります。自分のプレゼントを受け取る人がいないものに○をつけよう。' + figBox({ kind: 'list', caption: X.figure.caption, groups: X.figure.groups.filter(g => g.head === 'B') }, 'all'),
        solution: (count ? `受け取り方は全部で ${X.total} 通り。そのうち、${what}のは○の ${X.fav} 通り。<br>答え：${X.fav} 通り` : probSolution(X.total, X.fav, what)) + figBox(X.figure, 'all'),
        matchers: count ? [mk('PROB-CONDITION', X.total - 1, '「4人とも自分のプレゼントを受け取る」1通りをのぞくだけでは足りません。1人でも自分のを受け取る場合は、すべてのぞきます。')]
          : [mk('PROB-CONDITION', fv(X.total - 1, X.total), '1人でも自分のプレゼントを受け取る場合は、すべてのぞきます。')],
        point: '樹形図で1つずつ書き出し、条件に合うものに印をつけて数えよう。'
      };
    }
  });

  /* --- Q7 少なくとも1つ --- */
  def({
    id: 'c7-coins', tag: 'prob.complement', ask: 'prob', safe: { n: 3 },
    gen: r => ({ n: pick(r, [2, 3]) }),
    event: p => ({ model: { pools: Array(p.n).fill(COIN), trials: p.n, replace: true, ordered: true }, events: [{ key: 'e', mark: '○', pred: v => headsOf(v) >= 1 }] }),
    alt: p => [2 ** p.n - 1],
    figOpts: p => ({ title: `硬貨${coinNames(p.n)}の表と裏の出方の樹形図`, desc: `左から硬貨${coinNames(p.n)}の順に枝分かれする。` }),
    build: (p, X) => {
      const f = frac(X.fav, X.total);
      return {
        prompt: `硬貨${coinNames(p.n)}の${p.n}枚を同時に投げます。少なくとも1枚は表が出る確率を求めなさい。${LIKELY.coin}`,
        hint1: '「少なくとも1枚は表が出る」が起こらないのは、どんな場合かな。起こらない確率を先に求めて、1からひく方法があります。',
        hint2: 'まず、硬貨Aが表の枝（色のついた枝）を見て、表が1枚以上ある出方に○をつけよう。' + figBox(X.figure, 'first'),
        solution: `表と裏の出方は全部で ${X.total} 通り。「少なくとも1枚は表」が起こらないのは、${p.n}枚とも裏の1通りだけ。<br>確率は ${M(`1-\\dfrac{1}{${X.total}}=${dfracLatex(f)}`)}<br>答え：${M(dfracLatex(f))}` + figBox(X.figure, 'all'),
        matchers: [mk('PROB-CONDITION', fv(1, X.total), '求めたのは「すべて裏」の確率（起こらない確率）かもしれません。1からひこう。'), mk('PROB-DENOMINATOR', fv(p.n, p.n + 1), '表の枚数（0枚・1枚…）は同様に確からしくありません。硬貨を区別した出方で数えよう。'), mk('PROB-DUPLICATE', fv(p.n, 2), '1枚ずつの確率を足すと、重なりを2回数えてしまいます。起こらない確率を1からひこう。')],
        point: '「少なくとも1つ」は、起こらない確率を1からひくと求めやすい。'
      };
    }
  });
  const DIE_COND = { even: { text: '偶数', f: n => n % 2 === 0 }, mult3: { text: '3の倍数', f: n => n % 3 === 0 }, six: { text: '6', f: n => n === 6 }, one: { text: '1', f: n => n === 1 } };
  def({
    id: 'c7-dice', tag: 'prob.complement', ask: 'prob', safe: { cond: 'even' },
    gen: r => ({ cond: pick(r, ['even', 'mult3', 'six', 'one']) }),
    event: p => { const g = DIE_COND[p.cond].f, f = (a, b) => g(a) || g(b); return { model: diceModel(), events: [{ key: 'e', mark: '○', pred: dicePred(f) }], f }; },
    alt: p => { const q = DIE.filter(x => DIE_COND[p.cond].f(x.n)).length; return [36 - (6 - q) * (6 - q)]; },
    build: (p, X) => {
      const c = DIE_COND[p.cond].text, q = DIE.filter(x => DIE_COND[p.cond].f(x.n)).length, notN = (6 - q) * (6 - q), f = frac(X.fav, 36);
      return {
        prompt: `${DICE2}少なくとも一方のさいころの目が${c}になる確率を求めなさい。${LIKELY.dice}`,
        hint1: `「少なくとも一方が${c}」が起こらないのは、どちらの目も${c}でないときです。起こらない確率を先に求めて、1からひく方法があります。`,
        hint2: `表で考えよう。まず大きいさいころが1の行（色のついた行）で、少なくとも一方が${c}のマスに○をつけよう。` + figBox(X.figure, 'first'),
        solution: `どちらの目も${c}でないのは ${M(`${6 - q}\\times${6 - q}=${notN}`)}（通り）。<br>確率は ${M(`1-\\dfrac{${notN}}{36}=${dfracLatex(f)}`)}<br>答え：${M(dfracLatex(f))}` + figBox(X.figure, 'all'),
        matchers: [mk('PROB-CONDITION', fv(notN, 36), '求めたのは「どちらも' + c + 'でない」確率（起こらない確率）かもしれません。1からひこう。'), mk('PROB-DUPLICATE', fv(2 * q, 6), '大と小の確率を足すと、両方が' + c + 'の場合を2回数えてしまいます。'), mk('PROB-OMISSION', fv(q * q, 36), '両方とも' + c + 'の場合だけでなく、一方だけが' + c + 'の場合も入ります。')],
        point: '「少なくとも一方」は、どちらも当てはまらない場合を全体からひこう。'
      };
    }
  });
  def({
    id: 'c7-balls', tag: 'prob.complement', ask: 'prob', safe: { a: 2, b: 3 },
    gen: r => ({ a: int(r, 1, 3), b: int(r, 2, 3) }),
    event: p => ({ model: ballModel(p.a, p.b, false, false), events: [{ key: 'e', mark: '○', pred: v => v[0].red || v[1].red }] }),
    alt: p => [C2(p.a + p.b) - C2(p.b)],
    figOpts: () => ({ caption: '同時に取り出すので、同じ組を2回数えないよう右上半分のマスだけを使う' }),
    build: (p, X) => {
      const notN = C2(p.b), f = frac(X.fav, X.total);
      return {
        prompt: `袋の中に、赤玉が${p.a}個、白玉が${p.b}個入っています。この袋から同時に2個の玉を取り出すとき、少なくとも1個は赤玉である確率を求めなさい。${LIKELY.ball}`,
        hint1: '「少なくとも1個は赤玉」が起こらないのは、2個とも白玉のときです。玉は赤1・白1 のように区別して、2個の組で考えよう。',
        hint2: '表で考えよう。同時に取り出すので、同じ組を2回数えないように右上半分のマスだけを使います。まず1個目が ' + X.figure.rows[0] + ' の行（色のついた行）で、赤玉が入るマスに○をつけよう。' + figBox(X.figure, 'first'),
        solution: `2個の組は全部で ${X.total} 通り。2個とも白玉の組は ${notN} 通り。<br>確率は ${M(`1-\\dfrac{${notN}}{${X.total}}=${dfracLatex(f)}`)}<br>答え：${M(dfracLatex(f))}` + figBox(X.figure, 'all'),
        matchers: [mk('PROB-CONDITION', fv(notN, X.total), '求めたのは「2個とも白玉」の確率（起こらない確率）かもしれません。1からひこう。'), mk('PROB-DENOMINATOR', p.a >= 2 ? fv(2, 3) : fv(1, 2), '「赤赤・赤白・白白」のような色の組は同様に確からしくありません。玉を区別して数えよう。')],
        point: '玉を区別して組を数え、「少なくとも1個」は起こらない場合を全体からひこう。'
      };
    }
  });

  /* --- Q8 比べる（A・B・同じ）／すべて選ぶ --- */
  const CMP_LABEL = { A: 'Aのほうが起こりやすい', B: 'Bのほうが起こりやすい', same: 'AとBの起こりやすさは同じ' };
  const CMP_TAIL = '次のAとBでは、どちらのほうが起こりやすいですか。起こりやすいとは、起こる確率が大きいことです。';
  function cmpAnswer(fa, fb) { return fa > fb ? 'A' : fa < fb ? 'B' : 'same'; }
  function cmpSolution(X, ta, tb) {
    const fa = frac(X.favs[0], X.total), fb = frac(X.favs[1], X.total);
    return `全部で ${X.total} 通り。<br>A（${ta}）は ${X.favs[0]} 通りで、確率は ${M(dfracLatex(fa))}。<br>B（${tb}）は ${X.favs[1]} 通りで、確率は ${M(dfracLatex(fb))}。<br>答え：${CMP_LABEL[X.answerId]}`;
  }
  def({
    id: 'k8-lottery', tag: 'prob.complement', ask: 'comparison', safe: { N: 5, w: 2, order: ['A', 'B', 'same'] },
    gen: r => { const N = int(r, 4, 6); return { N, w: int(r, 1, Math.min(3, N - 1)), order: shuffle(r, ['A', 'B', 'same']) }; },
    event: p => ({ model: lotModel(p.N, p.w, ['1人目', '2人目']), events: [{ key: 'A', mark: 'A', pred: v => v[0].win }, { key: 'B', mark: 'B', pred: v => v[1].win }] }),
    alt: p => [p.w * (p.N - 1), (p.N - 1) * p.w],
    figOpts: () => ({ caption: LOT_CAPTION + '。A は1人目が当たり、B は2人目が当たり' }),
    build: (p, X) => ({
      prompt: `${p.N}本のくじの中に、当たりくじが${p.w}本あります。このくじを、まず1人目が1本引き、引いたくじを戻さずに、続けて2人目が1本引きます。${CMP_TAIL}<br>A：1人目が当たりくじを引く<br>B：2人目が当たりくじを引く<br>${LIKELY.lot}`,
      hint1: 'AとBのそれぞれの確率を求めて比べよう。くじは当1・外1 のように区別して、(1人目, 2人目) の組で考えます。',
      hint2: `表で考えよう。まず1人目が ${X.figure.rows[0]} を引いた行（色のついた行）で、Aになるマスと、Bになるマスに印をつけよう。` + figBox(X.figure, 'first'),
      solution: cmpSolution(X, '1人目が当たる', '2人目が当たる') + figBox(X.figure, 'all'),
      matchers: [mk('PROB-CONDITION', 'A', '先に引くほうが有利とはかぎりません。2人目が当たる場合を、1人目が当たる場合とはずれる場合に分けて数えよう。'), mk('PROB-CONDITION', 'B', '後に引くほうが有利とはかぎりません。1人目が当たる場合も、組で数えて比べよう。')],
      point: '起こりやすさは、確率を求めてから比べよう。くじは引く順番で当たりやすさが変わらない。'
    })
  });
  function sumCount(s) { return 6 - Math.abs(s - 7); }
  def({
    id: 'k8-sums', tag: 'prob.complement', ask: 'comparison', safe: { s1: 7, s2: 8, order: ['A', 'B', 'same'] },
    gen: r => {
      const order = shuffle(r, ['A', 'B', 'same']);
      if (r() < 0.2) { const s = int(r, 2, 6); return r() < 0.5 ? { s1: s, s2: 14 - s, order } : { s1: 14 - s, s2: s, order }; }
      for (;;) { const s1 = int(r, 2, 12), s2 = int(r, 2, 12); if (s1 !== s2 && sumCount(s1) !== sumCount(s2)) return { s1, s2, order }; }
    },
    event: p => ({ model: diceModel(), events: [{ key: 'A', mark: 'A', pred: dicePred((a, b) => a + b === p.s1) }, { key: 'B', mark: 'B', pred: dicePred((a, b) => a + b === p.s2) }], cell: v => v[0].n + v[1].n }),
    alt: p => [sumCount(p.s1), sumCount(p.s2)],
    figOpts: () => ({ caption: 'マスの数は2つの目の和' }),
    build: (p, X) => ({
      prompt: `${DICE2}${CMP_TAIL}<br>A：出た目の和が${p.s1}になる<br>B：出た目の和が${p.s2}になる<br>${LIKELY.dice}`,
      hint1: '和の 2〜12 は、同じように出るわけではありません。大小2つのさいころの36通りの出方で、AとBの場合の数を比べよう。',
      hint2: `表で考えよう。マスの数は2つの目の和です。まず大きいさいころが1の行（色のついた行）で、和が ${p.s1} と ${p.s2} のマスに印をつけよう。` + figBox(X.figure, 'first'),
      solution: cmpSolution(X, `和が${p.s1}`, `和が${p.s2}`) + figBox(X.figure, 'all'),
      matchers: [mk('PROB-DENOMINATOR', 'same', '和の1つ1つは同様に確からしくありません。表で、和がそれぞれの数になるマスを数えて比べよう。'), mk('PROB-OMISSION', 'A', '表で、AとBに当てはまるマスをもれなく数えて比べよう。'), mk('PROB-OMISSION', 'B', '表で、AとBに当てはまるマスをもれなく数えて比べよう。')],
      point: '起こりやすさは、同じ36通りの中の場合の数で比べよう。'
    })
  });
  const COLOR_SETS = { same: [[3, 1], [1, 3]], other: [[2, 2], [4, 1], [3, 2], [5, 1], [2, 3], [3, 3]] };
  def({
    id: 'k8-colors', tag: 'prob.complement', ask: 'comparison', safe: { a: 2, b: 2, order: ['A', 'B', 'same'] },
    gen: r => { const order = shuffle(r, ['A', 'B', 'same']); const ab = pick(r, r() < 0.2 ? COLOR_SETS.same : COLOR_SETS.other); return { a: ab[0], b: ab[1], order }; },
    event: p => ({ model: ballModel(p.a, p.b, false, false), events: [{ key: 'A', mark: 'A', pred: v => v[0].red === v[1].red }, { key: 'B', mark: 'B', pred: v => v[0].red !== v[1].red }] }),
    alt: p => [C2(p.a) + C2(p.b), p.a * p.b],
    figOpts: () => ({ caption: '同時に取り出すので右上半分のマスだけを使う。A は色が同じ、B は色がちがう' }),
    build: (p, X) => ({
      prompt: `袋の中に、赤玉が${p.a}個、白玉が${p.b}個入っています。この袋から同時に2個の玉を取り出します。${CMP_TAIL}<br>A：取り出した2個の玉の色が同じ<br>B：取り出した2個の玉の色がちがう<br>${LIKELY.ball}`,
      hint1: '玉は赤1・赤2 のように区別して、2個の組を全部書き出そう。同時に取り出すので、(赤1, 白1) と (白1, 赤1) は同じ組です。',
      hint2: `表で考えよう。同じ組を2回数えないように、右上半分のマスだけを使います。まず ${X.figure.rows[0]} の行（色のついた行）で、Aになるマスと、Bになるマスに印をつけよう。` + figBox(X.figure, 'first'),
      solution: cmpSolution(X, '色が同じ', '色がちがう') + figBox(X.figure, 'all'),
      matchers: [mk('PROB-DENOMINATOR', 'same', '「赤赤・赤白・白白」のような色の組は同様に確からしくありません。玉を区別して組を数えよう。'), mk('PROB-OMISSION', 'A', '玉を区別して、AとBに当てはまる組をもれなく数えて比べよう。'), mk('PROB-OMISSION', 'B', '玉を区別して、AとBに当てはまる組をもれなく数えて比べよう。')],
      point: '色だけでなく玉を区別して、組の数で比べよう。'
    })
  });
  const DICE_EVENTS = (() => {
    const ev = [];
    for (let s = 2; s <= 12; s++) ev.push({ key: 's' + s, text: `2つの目の和が${s}になる`, f: (a, b) => a + b === s });
    ev.push({ key: 'same', text: '2つの目が同じになる', f: (a, b) => a === b });
    for (let d = 1; d <= 5; d++) ev.push({ key: 'd' + d, text: `2つの目の差が${d}になる`, f: (a, b) => Math.abs(a - b) === d });
    ev.push({ key: 'podd', text: '2つの目の積が奇数になる', f: (a, b) => (a * b) % 2 === 1 });
    ev.push({ key: 'sumeven', text: '2つの目の和が偶数になる', f: (a, b) => (a + b) % 2 === 0 });
    ev.push({ key: 'ge10', text: '2つの目の和が10以上になる', f: (a, b) => a + b >= 10 });
    ev.push({ key: 'le4', text: '2つの目の和が4以下になる', f: (a, b) => a + b <= 4 });
    ev.push({ key: 'p12', text: '2つの目の積が12になる', f: (a, b) => a * b === 12 });
    ev.push({ key: 'p6', text: '2つの目の積が6になる', f: (a, b) => a * b === 6 });
    ev.push({ key: 'p4', text: '2つの目の積が4になる', f: (a, b) => a * b === 4 });
    ev.forEach(e => { e.count = diceCount(e.f); });
    return ev;
  })();
  const EVENT_BY_KEY = Object.fromEntries(DICE_EVENTS.map(e => [e.key, e]));
  const SELECT_TARGETS = [6, 4, 2, 3, 5];
  const KANA = ['ア', 'イ', 'ウ', 'エ'];
  def({
    id: 'k8-select', tag: 'prob.complement', ask: 'unorderedSet', safe: { target: 6, keys: ['s7', 's5', 'same', 'd2'] },
    gen: r => {
      const target = pick(r, SELECT_TARGETS);
      const yes = shuffle(r, DICE_EVENTS.filter(e => e.count === target)), no = shuffle(r, DICE_EVENTS.filter(e => e.count !== target));
      const k = int(r, 1, Math.min(3, yes.length));
      return { target, keys: shuffle(r, yes.slice(0, k).concat(no.slice(0, 4 - k))).map(e => e.key) };
    },
    event: p => ({ model: diceModel(), events: p.keys.map((key, i) => ({ key: KANA[i], text: EVENT_BY_KEY[key].text, mark: '', pred: dicePred(EVENT_BY_KEY[key].f) })), cell: v => `${v[0].n},${v[1].n}` }),
    alt: p => p.keys.map(k => { const f = EVENT_BY_KEY[k].f; let c = 0; for (let a = 1; a <= 6; a++) for (let b = 1; b <= 6; b++) if (f(a, b)) c++; return c; }),
    build: (p, X) => {
      const tf = frac(p.target, 36);
      return {
        prompt: `${DICE2}次のア〜エのうち、起こる確率が ${M(dfracLatex(tf))} になるものを、すべて選びなさい。${LIKELY.dice}`,
        hint1: '大小2つのさいころの目の出方は36通りです。ア〜エのそれぞれについて、当てはまる (大, 小) の組を数えよう。',
        hint2: `確率が ${M(dfracLatex(tf))} になるのは、36通りのうち ${p.target} 通りのときです。ア〜エを1つずつ、表で数えて確かめよう。` + figBox(X.figure, 'none'),
        solution: X.ev.events.map((e, i) => `${e.key}：${e.text} … ${X.favs[i]} 通りで、確率は ${M(dfracLatex(frac(X.favs[i], 36)))}${X.favs[i] === p.target ? '（当てはまる）' : ''}`).join('<br>') + `<br>答え：${X.answerIds.join('、')}` + figBox(X.figure, 'none'),
        matchers: [], point: 'ア〜エを1つずつ数えて確かめ、当てはまるものをすべて選ぼう。'
      };
    }
  });

  /* --- Q9 条件を変えた問題（Q3・Q4 と別のテンプレート） --- */
  def({
    id: 'n9-divisor', tag: 'prob.number_condition', ask: 'prob', safe: { dir: 'small' },
    gen: r => ({ dir: pick(r, ['small', 'big']) }),
    event: () => { const f = (a, b) => a % b === 0; return { model: diceModel(), events: [{ key: 'e', mark: '○', pred: dicePred(f) }], f }; },
    alt: () => { let c = 0; for (let a = 1; a <= 6; a++) for (let d = 1; d <= a; d++) if (a % d === 0) c++; return [c]; },
    build: (p, X) => {
      const cond = p.dir === 'small' ? '小さいさいころの出た目が、大きいさいころの出た目の約数になる' : '大きいさいころの出た目が、小さいさいころの出た目の倍数になる';
      const nontriv = diceCount((a, b) => a % b === 0 && b !== 1 && b !== a);
      const out = diceProbBuild(cond, p.dir === 'small' ? '小の目が大の目の約数になる' : '大の目が小の目の倍数になる', '大きいさいころの目の1つ1つについて、その約数を書き出そう。1 とその数自身も約数です。', X,
        [mk('PROB-CONDITION', fv(nontriv, 36), '1 とその数自身も約数にふくめます。たとえば 4 の約数は 1、2、4 です。')], '約数は 1 とその数自身もふくめて、もれなく書き出そう。');
      out.prompt = `${DICE2}${cond}確率を求めなさい。ただし、1 とその数自身も約数にふくめます。${LIKELY.dice}`;
      return out;
    }
  });
  def({
    id: 'n9-square', tag: 'prob.number_condition', ask: 'prob', safe: { op: 'prod' },
    gen: r => ({ op: pick(r, ['prod', 'sum']) }),
    event: p => { const sq = x => Number.isInteger(Math.sqrt(x)); const f = p.op === 'prod' ? (a, b) => sq(a * b) : (a, b) => sq(a + b); return { model: diceModel(), events: [{ key: 'e', mark: '○', pred: dicePred(f) }], cell: v => (p.op === 'prod' ? v[0].n * v[1].n : v[0].n + v[1].n), f }; },
    alt: p => (p.op === 'prod' ? [6 + 2] : [sumCount(4) + sumCount(9)]), // 積：同じ目6通り＋(1,4)(4,1)、和：4 と 9
    figOpts: p => ({ caption: `マスの数は2つの目の${p.op === 'prod' ? '積' : '和'}` }),
    build: (p, X) => {
      const w = p.op === 'prod' ? '積' : '和';
      const ms = p.op === 'prod' ? [mk('PROB-CONDITION', fv(X.fav - 1, 36), '1 も平方数（1=1²）です。(1, 1) も入ります。')] : [];
      const out = diceProbBuild(`出た目の${w}が平方数になる`, `${w}が平方数になる`, `${w}がとりうる値の中から、平方数（1、4、9、16、25、36 …）を探そう。`, X, ms, '平方数は、ある整数を2乗した数。1 も平方数です。');
      out.prompt = `${DICE2}出た目の${w}が平方数になる確率を求めなさい。ただし、平方数とは、${M('1=1^2')}、${M('4=2^2')} のように、ある整数を2乗した数のことです。${LIKELY.dice}`;
      return out;
    }
  });
  const R9_BALLS = [[1, 2], [2, 1], [2, 2], [1, 3], [3, 1], [2, 3], [3, 2]];
  def({
    id: 'r9-balls-diff', tag: 'prob.replace', ask: 'prob', safe: { a: 2, b: 2, rep: true },
    gen: r => { const ab = pick(r, R9_BALLS); return { a: ab[0], b: ab[1], rep: r() < 0.5 }; },
    event: p => ({ model: ballModel(p.a, p.b, p.rep), events: [{ key: 'e', mark: '○', pred: v => v[0].red !== v[1].red }] }),
    alt: p => [2 * p.a * p.b],
    build: (p, X) => {
      const swap = countEvent(ballModel(p.a, p.b, !p.rep), X.ev.events[0].pred);
      return {
        prompt: `袋の中に、赤玉が${p.a}個、白玉が${p.b}個入っています。この袋から玉を1個取り出して色を調べ、${p.rep ? 'それを袋に戻してから' : '取り出した玉は戻さずに'}、もう1個取り出します。1回目と2回目で、取り出した玉の色がちがう確率を求めなさい。${LIKELY.ball}`,
        hint1: `同じ色の玉も区別して考えよう。「色がちがう」には、1回目が赤で2回目が白の場合と、その逆の場合があります。1回目の玉を${p.rep ? '戻す' : '戻さない'}ことにも気をつけよう。`,
        hint2: `表で考えよう。縦が1回目、横が2回目に取り出す玉です。${p.rep ? '' : '同じ玉を2回取り出すことはないので、そのマスは「—」です。'}まず1回目が ${X.figure.rows[0]} の行（色のついた行）で、色がちがうマスに○をつけよう。` + figBox(X.figure, 'first'),
        solution: probSolution(X.total, X.fav, '色がちがう') + figBox(X.figure, 'all'),
        matchers: [mk('PROB-REPLACE', fv(swap.fav, swap.total), `取り出した玉を${p.rep ? '戻す' : '戻さない'}ことを確かめよう。`), mk('PROB-DENOMINATOR', fv(1, 2), '「赤赤・赤白・白赤・白白」の4つは同様に確からしくありません。玉を区別して数えよう。'), mk('PROB-OMISSION', fv(X.fav / 2, X.total), '「赤→白」だけでなく「白→赤」の場合も入ります。')],
        point: '玉を区別して、取り出す順番ごとの組で数えよう。'
      };
    }
  });

  /* --- Q10 転移（2つ以上の条件。中3の内容は Q10 だけ） --- */
  const EQ_COND = {
    int: { text: '整数になる', f: (a, b) => b % a === 0, wrong: null },
    lt1: { text: '1より小さくなる', f: (a, b) => b < a, wrong: { f: (a, b) => b <= a, msg: '「1より小さい」には、解が1のときはふくみません。' } },
    ge2: { text: '2以上になる', f: (a, b) => b >= 2 * a, wrong: { f: (a, b) => b > 2 * a, msg: '「2以上」には、解が2のときもふくみます。' } }
  };
  def({
    id: 'x10-eq', tag: 'prob.transfer', ask: 'prob', safe: { cond: 'int' },
    gen: r => ({ cond: pick(r, ['int', 'lt1', 'ge2']) }),
    event: p => ({ model: diceModel(), events: [{ key: 'e', mark: '○', pred: dicePred(EQ_COND[p.cond].f) }], f: EQ_COND[p.cond].f }),
    alt: p => { let c = 0; for (let a = 1; a <= 6; a++) for (let b = 1; b <= 6; b++) { const ok = p.cond === 'int' ? Number.isInteger(b / a) : p.cond === 'lt1' ? b / a < 1 : b / a >= 2; if (ok) c++; } return [c]; },
    figOpts: () => ({ caption: '縦が a（大きいさいころ）、横が b（小さいさいころ）' }),
    build: (p, X) => {
      const c = EQ_COND[p.cond];
      const out = diceProbBuild('', `解が${c.text}`, `方程式 ${M('ax=b')} の解は ${M('x=\\dfrac{b}{a}')} です。${M('a')} の値ごとに、条件に合う ${M('b')} を探そう。`, X,
        c.wrong ? [mk('PROB-CONDITION', fv(diceCount(c.wrong.f), 36), c.wrong.msg)] : [], '解を a、b の式で表し、a の値ごとに条件に合う b を数えよう。');
      out.prompt = `${DICE2}${AB_TEXT}${M('x')} についての方程式 ${M('ax=b')} の解が${c.text}確率を求めなさい。${LIKELY.dice}`;
      out.solution = probSolution(X.total, X.fav, `解が${c.text}`, `解は ${M('x=\\dfrac{b}{a}')}。a の値ごとに条件に合う b を数えます。<br>`) + figBox(X.figure, 'all');
      return out;
    }
  });
  const TRI_COND = {
    eq2: { text: '2', f: (a, b) => a * b === 4, wrong: (a, b) => a * b === 2 },
    eq3: { text: '3', f: (a, b) => a * b === 6, wrong: (a, b) => a * b === 3 },
    eq6: { text: '6', f: (a, b) => a * b === 12, wrong: (a, b) => a * b === 6 },
    int: { text: '整数', f: (a, b) => (a * b) % 2 === 0, wrong: null },
    le4: { text: '4以下', f: (a, b) => a * b <= 8, wrong: (a, b) => a * b <= 4 }
  };
  def({
    id: 'x10-tri', tag: 'prob.transfer', ask: 'prob', safe: { cond: 'eq3' },
    gen: r => ({ cond: pick(r, ['eq2', 'eq3', 'eq6', 'int', 'le4']) }),
    event: p => ({ model: diceModel(), events: [{ key: 'e', mark: '○', pred: dicePred(TRI_COND[p.cond].f) }], cell: v => v[0].n * v[1].n, f: TRI_COND[p.cond].f }),
    alt: p => { let c = 0; for (let a = 1; a <= 6; a++) for (let b = 1; b <= 6; b++) { const S2 = a * b; const ok = p.cond === 'int' ? S2 % 2 === 0 : p.cond === 'le4' ? S2 <= 8 : S2 === 2 * Number(TRI_COND[p.cond].text); if (ok) c++; } return [c]; },
    figOpts: () => ({ caption: 'マスの数は ab（面積の2倍）' }),
    build: (p, X) => {
      const c = TRI_COND[p.cond], what = `面積が${c.text}になる`;
      const out = diceProbBuild('', what, `三角形OABは、OA を底辺、OB を高さとする直角三角形です。面積は ${M('\\dfrac{ab}{2}')} です。`, X,
        c.wrong ? [mk('PROB-CONDITION', fv(diceCount(c.wrong), 36), '三角形の面積は「底辺×高さ÷2」です。÷2 をわすれていないかな。')] : [], '面積を a、b の式で表してから、条件に合う組を数えよう。');
      out.prompt = `${DICE2}${AB_TEXT}座標平面上に、3点 ${M('O(0,\\,0)')}、${M('A(a,\\,0)')}、${M('B(0,\\,b)')} をとります。三角形OABの面積が${c.text}になる確率を求めなさい。ただし、座標の1目もりを1とします。${LIKELY.dice}`;
      return out;
    }
  });
  const SQRT_EXPR = {
    '10a+b': { latex: '10a+b', f: (a, b) => 10 * a + b, note: '（10a+b は、十の位が a、一の位が b の2けたの整数です。）' },
    'ab+1': { latex: 'ab+1', f: (a, b) => a * b + 1, note: '' },
    '2a+b': { latex: '2a+b', f: (a, b) => 2 * a + b, note: '' }
  };
  def({
    id: 'x10-sqrt', tag: 'prob.transfer', ask: 'prob', safe: { expr: '2a+b' },
    gen: r => ({ expr: pick(r, ['10a+b', 'ab+1', '2a+b']) }),
    event: p => { const g = SQRT_EXPR[p.expr].f, f = (a, b) => Number.isInteger(Math.sqrt(g(a, b))); return { model: diceModel(), events: [{ key: 'e', mark: '○', pred: dicePred(f) }], cell: v => g(v[0].n, v[1].n), f }; },
    alt: p => { const g = SQRT_EXPR[p.expr].f; let c = 0; for (let a = 1; a <= 6; a++) for (let b = 1; b <= 6; b++) { const x = g(a, b); for (let k = 1; k * k <= x; k++) if (k * k === x) c++; } return [c]; },
    figOpts: p => ({ caption: `マスの数は ${p.expr} の値` }),
    build: (p, X) => {
      const e = SQRT_EXPR[p.expr], what = `${M(`\\sqrt{${e.latex}}`)} が整数になる`;
      const out = diceProbBuild('', what, `${M(`\\sqrt{${e.latex}}`)} が整数になるのは、${M(e.latex)} が平方数（1、4、9、16、25、36、49、64 …）のときです。`, X, [], '根号の中が平方数になる組を探そう。');
      out.prompt = `${DICE2}${AB_TEXT}${e.note}${what}確率を求めなさい。${LIKELY.dice}`;
      return out;
    }
  });

  const TEMPLATES = Object.values(T);

  /* ---------- 問題の組み立て ---------- */
  function askOf(tpl, p) { return tpl.askOf ? tpl.askOf(p) : tpl.ask; }
  function sameFrac(a, b) { return a.n * b.d === b.n * a.d; }
  function buildQuestion(tpl, params) {
    const ev = tpl.event(params);
    const m = ev.model;
    const counts = ev.events.map(e => countEvent(m, e.pred));
    const total = counts[0].total;
    const favs = counts.map(c => c.fav);
    const comp = ev.events.map(e => countByComplement(m, e.pred));
    const alt = tpl.alt(params);
    const figOpts = tpl.figOpts ? tpl.figOpts(params) : {};
    const figure = buildFigure(m, ev.events, ev.cell, figOpts);
    const ask = askOf(tpl, params);
    const X = { ev, total, fav: favs[0], favs, figure };
    let answerSpec, answerLatex = '', answerHtml, unit = '';
    if (ask === 'count') {
      answerSpec = { kind: 'integer', canonicalValue: { n: favs[0], d: 1 }, formPolicy: { requireReducedFraction: true, decimalEquivalent: true, units: ['通り'] }, choices: [] };
      answerLatex = String(favs[0]); unit = '通り'; answerHtml = `${M(answerLatex)} 通り`;
    } else if (ask === 'prob') {
      const f = frac(favs[0], total);
      answerSpec = { kind: 'rational', canonicalValue: f, formPolicy: { requireReducedFraction: true, decimalEquivalent: true, units: [] }, choices: [] };
      answerLatex = fracLatex(f); answerHtml = M(dfracLatex(f));
    } else if (ask === 'comparison') {
      X.answerId = cmpAnswer(favs[0], favs[1]);
      const choices = params.order.map(id => ({ id, label: CMP_LABEL[id], text: CMP_LABEL[id] }));
      answerSpec = { kind: 'comparison', canonicalValue: X.answerId, formPolicy: { selectOne: true }, choices };
      answerHtml = escXml(CMP_LABEL[X.answerId]);
    } else {
      const target = params.target;
      X.answerIds = ev.events.filter((e, i) => favs[i] === target).map(e => e.key);
      const choices = ev.events.map(e => ({ id: e.key, label: e.key, text: e.text }));
      answerSpec = { kind: 'unorderedSet', canonicalValue: X.answerIds.slice().sort(), formPolicy: { wholeSet: true }, choices };
      answerHtml = escXml(choices.filter(c => X.answerIds.includes(c.id)).map(c => `${c.label}（${c.text}）`).join('、'));
    }
    const o = tpl.build(params, X);
    // 誤答の見立て：正答と同じ値・1をこえる値・負の値・重なる値は出さない
    const seen = new Set();
    const matchers = (o.matchers || []).map(mm => {
      let value = mm.value;
      if (ask === 'count') { if (typeof value !== 'number' || !Number.isInteger(value) || value < 0 || value === favs[0]) return null; value = String(value); }
      else if (ask === 'prob') {
        const f = typeof value === 'number' ? { n: value, d: 1 } : value;
        if (!f || f.n < 0 || f.n > f.d || sameFrac(f, answerSpec.canonicalValue)) return null;
        value = fracLatex(frac(f.n, f.d));
      } else if (ask === 'comparison') { if (value === X.answerId) return null; }
      else return null;
      if (seen.has(value)) return null;
      seen.add(value);
      return { code: mm.code, value, message: mm.message };
    }).filter(Boolean);
    const promptParts = [{ type: 'html', value: o.prompt }];
    return {
      templateId: tpl.id, courseId: COURSE_ID, trackId: null, subskillTag: tpl.tag, coverageGroup: [TAG_GROUP[tpl.tag]], group: TAG_GROUP[tpl.tag],
      responseMode: 'short', generatedParams: params, promptParts, prompt: o.prompt,
      diagramModel: { type: 'sampleSpace', trials: m.trials, replace: !!(m.pools || m.replace), ordered: m.ordered !== false, pools: Array.from({ length: m.trials }, (_, k) => poolAt(m, k).map(x => x.label)), figure: figure.kind },
      diagram: tpl.inQuestion ? figure : null, figure,
      answerSpec, answerKind: answerSpec.kind, answerLatex, answer: answerHtml, unit,
      misconceptionCodes: Array.from(new Set(matchers.map(x => x.code))), diagnosticMatchers: matchers, generalPoint: o.point,
      hints: [o.hint1, o.hint2, o.solution], hintScope: ['none', 'none', 'giveUp'],
      hintHighlights: tpl.inQuestion ? ['none', 'first', 'all'] : [null, null, null],
      solution: o.solution, workedSolution: o.solution, rubric: null,
      generatorConstraints: ['標本空間を順序付きの組で全列挙', '確率は0〜1の既約分数', '各結果は同様に確からしい'],
      eligibleBlueprintYears: EVIDENCE_YEARS,
      provenance: { rngVersion: RNG_VERSION, origin: 'original', note: '沖縄県入試の出題構造だけを参考にした独自生成' },
      verify: { total, favs, complement: comp.map(c => c.fav), complementTotal: comp[0].total, alt, ordered: counts.map(c => ({ total: c.totalOrdered, fav: c.favOrdered })) }
    };
  }
  function fingerprintOf(q) {
    const core = { courseId: q.courseId, templateId: q.templateId, generatedParams: q.generatedParams, answerSpec: { kind: q.answerSpec.kind, canonicalValue: q.answerSpec.canonicalValue } };
    return q.templateId + ':' + fnvParts([canonical(core)]).toString(16).padStart(8, '0');
  }
  function templateSeed(seed, mode, slot) { return fnvParts([seed >>> 0, mode, slot, COURSE_ID]); }
  function makeQuestion(templateId, tSeed, excluded, slot) {
    const tpl = T[templateId];
    if (!tpl) throw new Error('知らないテンプレート: ' + templateId);
    const finish = (q, qSeed, retry) => {
      q.fingerprint = fingerprintOf(q); q.seed = qSeed; q.questionSeed = qSeed; q.templateSeed = tSeed; q.retry = retry;
      q.difficulty = SLOT_DIFFICULTY[slot] || 2;
      return q;
    };
    for (let retry = 0; retry < MAX_RETRY; retry++) {
      const qSeed = fnvParts([tSeed >>> 0, templateId, retry]);
      const params = tpl.gen(mulberry32(qSeed));
      const q = finish(buildQuestion(tpl, params), qSeed, retry);
      if (excluded && excluded.has(q.fingerprint)) continue;
      return q;
    }
    // 予備：検査で成り立つことを確かめた固定の値
    return finish(buildQuestion(tpl, tpl.safe), 0, MAX_RETRY);
  }

  /* ---------- 1セット10問の並び（SPEC §7-2） ---------- */
  const SLOT_POOLS = {
    0: ['s1-coins', 's1-dice', 's1-cards'],
    1: ['t2-coins', 't2-table'],
    2: ['r3-balls', 'r3-cards'],
    3: ['n4-summult', 'n4-product', 'n4-twodigit'],
    4: ['m5-polygon', 'm5-point'],
    5: ['p6-choose', 'p6-officer', 'p6-lottery', 'p6-gift'],
    6: ['c7-coins', 'c7-dice', 'c7-balls'],
    // Q8 は「比べる」を約7割（くじ1：和2：色2）、「すべて選ぶ」を約3割
    7: ['k8-select', 'k8-sums', 'k8-sums', 'k8-colors', 'k8-colors', 'k8-lottery'],
    8: ['r3-balls', 'r3-cards', 'n4-summult', 'n4-product', 'n4-twodigit', 'n9-divisor', 'n9-square', 'r9-balls-diff'],
    9: ['x10-eq', 'x10-tri', 'x10-sqrt']
  };
  function planSession(seed, mode) {
    const ids = [];
    for (let k = 0; k < 10; k++) {
      const r = mulberry32(templateSeed(seed, mode || 'normal', k));
      let pool = SLOT_POOLS[k];
      if (k === 7) { pool = r() < 0.3 ? ['k8-select'] : pool.filter(x => x !== 'k8-select'); }
      if (k === 8) pool = pool.filter(x => !ids.includes(x));
      ids.push(pick(r, pool));
    }
    return ids;
  }
  // slots を省くと通常の10問。復習では、まちがえた問題の templateId の並びと、出題済みの fingerprint を渡す
  function makeSession(seed, slots, excludedFingerprints, mode) {
    const m = mode || (slots ? 'review' : 'normal');
    const ids = slots || planSession(seed, m);
    const excluded = new Set(excludedFingerprints || []);
    return ids.map((id, i) => {
      const q = makeQuestion(id, templateSeed(seed, m, i), excluded, slots ? 4 : i);
      if (slots) q.difficulty = 2;
      excluded.add(q.fingerprint);
      q.slot = i; q.replayId = fnvParts([q.fingerprint]).toString(36);
      return q;
    });
  }
  // 図の描き直し（Q2 のヒント・解説で使う）。mode: 'none' | 'first' | 'all'
  function figureHtml(q, mode, id) { return q && q.diagram ? renderFigure(q.diagram, mode || 'none', id) : ''; }
  // 検査用：問題のテンプレートと params から事象を作り直す
  function eventOf(q) { return T[q.templateId].event(q.generatedParams); }

  window.ProbQuestions = { COURSE_ID, RNG_VERSION, SCHEMA_VERSION, COVERAGE_REQUIRED_GROUPS, COVERAGE_GROUP_MAP, TAG_GROUP, TEMPLATES, SLOT_POOLS, TREE_MAX_LEAVES, planSession, makeQuestion, makeSession, figureHtml, renderFigure, enumerate, valuesOf, countEvent, countByComplement, eventOf, fnvParts, mulberry32, canonical, frac };
})();

// ===== 採点（DOM に触らない。回帰テストからも呼ぶ） =====
// gradeAnswer(question, raws) → { status, kind, reason, message, flags, studentLatex, studentText, code?, diagnosis? }
//   数の答え（integer・rational）: raws[0] が入力欄の LaTeX。NyushiCore.gradeValue で採点する。
//   選ぶ答え（comparison・unorderedSet）: raws は選んだ選択肢の id の配列。
//   status: correct / notReduced / negDenominator / wrong / unreadable / empty（empty・unreadable は採点しない・消費しない）
var PROB_MESSAGES = {
  empty: '答えを入力してから決定しよう。',
  choose: '答えを選んでから決定しよう。',
  one: '1つだけ選んでから決定しよう。',
  unit: '％や単位は付けずに、分数か小数で答えよう。',
  unknown: '選択肢を選び直してから決定しよう。',
  missing: '選び不足：当てはまるものが、まだほかにもあるよ。',
  extra: '選びすぎ：当てはまらないものが入っているよ。',
  both: '当てはまらないものを選んでいて、当てはまるものの選び忘れもあるよ。'
};
// 確率の答えに ％ や「通り」などの単位を書いたか
var PROB_UNIT_RE = /%|％|\\%|\\percent|パーセント|通り|\\text\{\s*通/;
function probChoiceText(question, ids) {
  var cs = (question.answerSpec && question.answerSpec.choices) || [];
  return ids.map(function (id) {
    for (var i = 0; i < cs.length; i++) if (cs[i].id === id) return question.answerSpec.kind === 'unorderedSet' ? cs[i].label + '（' + cs[i].text + '）' : cs[i].text;
    return String(id);
  }).join('、');
}
function probGradeChoice(question, raws) {
  var spec = question.answerSpec, list = Array.isArray(raws) ? raws : (raws == null ? [] : [raws]);
  var ids = [];
  for (var i = 0; i < list.length; i++) { var s = list[i] == null ? '' : String(list[i]).trim(); if (s && ids.indexOf(s) < 0) ids.push(s); }
  var base = { status: 'empty', kind: 'incomplete', reason: 'empty', message: PROB_MESSAGES.choose, flags: { missing: [], extra: [] }, studentLatex: '', studentText: '', code: '', diagnosis: '' };
  var out = function (o) { for (var k in o) base[k] = o[k]; return base; };
  if (!ids.length) return out({});
  var valid = spec.choices.map(function (c) { return c.id; });
  for (var j = 0; j < ids.length; j++) if (valid.indexOf(ids[j]) < 0) return out({ status: 'unreadable', reason: 'UNKNOWN_CHOICE', message: PROB_MESSAGES.unknown });
  // 表示はいつも選択肢の並び順
  ids.sort(function (a, b) { return valid.indexOf(a) - valid.indexOf(b); });
  var text = probChoiceText(question, ids);
  if (spec.kind === 'comparison') {
    if (ids.length > 1) return out({ status: 'unreadable', reason: 'MULTIPLE', message: PROB_MESSAGES.one });
    if (ids[0] === spec.canonicalValue) return out({ status: 'correct', kind: 'correct', reason: '', message: '', studentText: text });
    var res = { status: 'wrong', kind: 'wrong', reason: 'value', message: '', studentText: text };
    var ms = question.diagnosticMatchers || [];
    for (var m = 0; m < ms.length; m++) if (ms[m].value === ids[0]) { res.code = ms[m].code; res.diagnosis = ms[m].message; break; }
    return out(res);
  }
  var want = spec.canonicalValue;
  var missing = want.filter(function (x) { return ids.indexOf(x) < 0; });
  var extra = ids.filter(function (x) { return want.indexOf(x) < 0; });
  var flags = { missing: missing, extra: extra };
  if (!missing.length && !extra.length) return out({ status: 'correct', kind: 'correct', reason: '', message: '', flags: flags, studentText: text });
  if (missing.length && extra.length) return out({ status: 'wrong', kind: 'wrong', reason: 'value', message: PROB_MESSAGES.both, flags: flags, studentText: text });
  if (missing.length) return out({ status: 'wrong', kind: 'wrong', reason: 'missing', message: PROB_MESSAGES.missing, flags: flags, studentText: text });
  return out({ status: 'wrong', kind: 'wrong', reason: 'extra', message: PROB_MESSAGES.extra, flags: flags, studentText: text });
}
function gradeAnswer(question, raws) {
  if (!question || !question.answerSpec) throw new Error('gradeAnswer: 問題に answerSpec がありません');
  var kind = question.answerSpec.kind;
  if (kind === 'comparison' || kind === 'unorderedSet') return probGradeChoice(question, raws);
  if (!question.answerLatex) throw new Error('gradeAnswer: 問題に answerLatex がありません');
  var raw = Array.isArray(raws) ? (raws[0] == null ? '' : String(raws[0])) : (raws == null ? '' : String(raws));
  var out = function (r, extra) {
    var o = { status: r.status, kind: r.kind || ((r.status === 'empty' || r.status === 'unreadable') ? 'incomplete' : r.status), reason: r.reason || '', message: r.message || '', flags: r.flags || {}, studentLatex: r.studentLatex || '', studentText: '', code: '', diagnosis: '' };
    if (extra) for (var k in extra) o[k] = extra[k];
    return o;
  };
  if (NyushiCore.isBlank(raw)) return out({ status: 'empty', kind: 'incomplete', reason: 'empty', message: PROB_MESSAGES.empty });
  if (kind === 'rational' && PROB_UNIT_RE.test(raw)) return out({ status: 'unreadable', kind: 'incomplete', reason: 'UNIT', message: PROB_MESSAGES.unit });
  var opts = kind === 'integer' ? { units: ['通り'] } : {};
  var r = NyushiCore.gradeValue(raw, question.answerLatex, opts);
  if (r.status === 'empty' || r.status === 'unreadable') return out(r, { message: r.message || PROB_MESSAGES.empty });
  var extra = {};
  // 誤答の見立て（値が一致したものだけ。一致しなければ一般的な確認ポイント）
  if (r.status === 'wrong' && question.diagnosticMatchers) {
    for (var i = 0; i < question.diagnosticMatchers.length; i++) {
      var m = question.diagnosticMatchers[i], mm;
      try { mm = NyushiCore.gradeValue(raw, m.value, opts); } catch (e) { continue; }
      if (mm && (mm.status === 'correct' || mm.status === 'notReduced' || mm.status === 'negDenominator')) { extra.code = m.code; extra.diagnosis = m.message; break; }
    }
  }
  return out(r, extra);
}
