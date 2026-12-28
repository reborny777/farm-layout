// The layout page. Everything is drawn as the game draws it: 2 picture pixels per unit, a thing stands on its foot (x, y), and what stands lower is in front.
{
const $ = id => document.getElementById(id), F = window.FARM, KINDS = F.kinds, SP = F.sprites, PLANS = window.PLANS
const GROUPS = {light:'ไฟ', seat:'ที่นั่ง', plant:'ดอกไม้และต้นไม้', work:'ของชาวบ้าน', show:'ของเด่น', sign:'ป้าย', big:'บ้านและของใหญ่'}
const NEED = {board:1, v_news:1, mailbox:1, crate:1, bench:1, pk_bench:1, sign_build:1, sign_barn:1} // people walk up to these: the ground before them stays free
const BUTTON = {board:1, v_news:1, v_tosell:1, mailbox:1, crate:1, sign_build:1, sign_barn:1, v_tobeach:1, v_tobarn:1, v_totown:1, b_sign:1}
const cv = $('c'), cx = cv.getContext('2d'), pics = {}
const S = {map:'town', plan:'now', things:[], undo:[], redo:[], sel:null, all:new Set(), multi:false, tip:'', zones:false, night:false, screen:false, group:'light', cam:{x:700, y:600, z:1}}
let W = 0, H = 0, dpr = 1, drag = null, dirty = true, shapes, atlas, problems = new Map(), shut = [], db = null, dbState = 'wait'
const map = () => F.maps[S.map], key = () => S.map + '-' + S.plan

// ---------- arrangements
const start = (m, plan) => {
  const p = PLANS.find(q => q.id === plan), list = p && p[m]
  const now = F.maps[m].things.map(([i, k, x, y, f]) => ({i, k, x, y, f}))
  if (!list) return now
  // arrangements made before houses could be moved do not name them: these stand where they stand today
  const late = p.v === 2 ? [] : now.filter(t => t.i[0] === 'b')
  const left = F.maps[m].things.filter(t => p.v === 2 || t[0][0] !== 'b').map(t => ({i:t[0], k:t[1], x:t[2], y:t[3], used:false})), got = []
  // what is in the game already keeps its number: first what has not moved, then the nearest of its kind
  for (const far of [0, Infinity]) list.forEach(([k, x, y], n) => {
    if (got[n]) return; let best = null, d = far + .1
    for (const t of left) if (!t.used && t.k === k && Math.hypot(t.x - x, t.y - y) < d) { best = t; d = Math.hypot(t.x - x, t.y - y) }
    if (best) { best.used = true; got[n] = best.i }
  })
  const out = list.map(([k, x, y, f, why], n) => ({i: got[n] || plan + n, k, x, y, f: f ? 1 : 0, ...(why ? {why} : {})}))
  return out.concat(late)
}
const full = (v, m) => v.v === 2 ? v.things : v.things.concat(start(m, 'now').filter(t => t.i[0] === 'b' && !v.things.some(q => q.i === t.i)))
const copy = l => l.map(t => ({...t}))
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b)

// ---------- what may stand where
const big = t => !!KINDS[t.k].big, firm = t => !!(KINDS[t.k].solid[0] || (KINDS[t.k].boxes || []).length)
const turn = (t, [a, b, c, d, ...more]) => t.f ? [t.x - c, t.y + b, t.x - a, t.y + d, ...more] : [t.x + a, t.y + b, t.x + c, t.y + d, ...more]
const parts = t => t.k === 'pk_frame' ? [[t.x - 84, t.y - 9, t.x - 38, t.y], [t.x + 38, t.y - 9, t.x + 84, t.y]] : KINDS[t.k].boxes ? KINDS[t.k].boxes.map(b => turn(t, b)) : [(([w, d]) => w ? [t.x - w / 2, t.y - d, t.x + w / 2, t.y] : [t.x - 6, t.y - 4, t.x + 6, t.y])(KINDS[t.k].solid)]
const box = t => parts(t).reduce((a, b) => [Math.min(a[0], b[0]), Math.min(a[1], b[1]), Math.max(a[2], b[2]), Math.max(a[3], b[3])], [1e9, 1e9, -1e9, -1e9])
const hit = (a, b) => a[0] < b[2] && a[2] > b[0] && a[1] < b[3] && a[3] > b[1]
const free = t => (KINDS[t.k].free || []).map(z => turn(t, z)) // what must stay open before a door or a shop: it goes where the house goes
// how far a thing stands from its place in the game; nothing for a new thing
let firsts = {}; const first = i => { const m = S.map; if (!firsts[m]) firsts[m] = new Map(F.maps[m].things.map(q => [q[0], q])); return firsts[m].get(i) }
const far = t => { const w = first(t.i); return w ? [t.x - w[2], t.y - w[3]] : null }
const moved = t => { const d = far(t); return !d || d[0] !== 0 || d[1] !== 0 }
// two things that kept their places to each other are as right as they are in the game
const together = (a, b) => { const p = far(a), q = far(b); return p && q && p[0] === q[0] && p[1] === q[1] }
// the ground in squares of 8: 0 free, 1 closed, 2 water; bridges, piers and tide pools lay their own squares over it
function cells(skip) {
  const m = map(), w = m.w / 8, g = new Uint8Array(w * m.h / 8); m.grid.forEach((q, y) => { for (let x = 0; x < w; x++) g[y * w + x] = q.charCodeAt(x) - 48 })
  for (const t of S.things) { const l = KINDS[t.k].lay; if (!l || skip && skip.has(t.i)) continue
    const x0 = Math.round((t.x + l[0]) / 8), y0 = Math.round((t.y + l[1]) / 8); l[2].forEach((q, y) => { for (let x = 0; x < q.length; x++) if (q[x] !== '.' && x0 + x >= 0 && x0 + x < w && y0 + y >= 0 && y0 + y < m.h / 8) g[(y0 + y) * w + x0 + x] = q.charCodeAt(x) - 48 }) }
  return g
}
function wrong(t, g) {
  const m = map(), k = KINDS[t.k]; if (t.k.startsWith('vil_')) return null
  const mine = parts(t), still = first(t.i) && !moved(t)
  if (!still) {
    if (t.x < 0 || t.x > m.w || t.y < 0 || t.y > m.h) return 'อยู่นอกแผนที่'
    if (k.any || k.rail) return null
    g = g || cells(); const w = m.w / 8
    for (const b of mine) {
      if (b[0] < 0 || b[2] > m.w || b[1] < 0 || b[3] > m.h) return 'อยู่นอกแผนที่'
      for (let y = Math.floor(b[1] / 8); y <= Math.floor((b[3] - .1) / 8); y++) for (let x = Math.floor(b[0] / 8); x <= Math.floor((b[2] - .1) / 8); x++) { const q = g[y * w + x]; if (q === 2) return 'ตรงนี้เป็นน้ำ'; if (q === 1 && !k.edge) return 'ตรงนี้เป็นริมน้ำ หน้าผา หรือแนวต้นไม้' }
      for (const z of m.zones) if (hit(b, z)) return z[4]
      for (const o of S.things) if (o !== t && KINDS[o.k].free && !together(o, t)) for (const z of free(o)) if (hit(b, z)) return z[4]
      if (firm(t) && !k.big) for (const [x0, y0, x1, y1, of] of m.ways || []) {
        if (of && gone(of)) continue
        const r = [Math.min(x0, x1) - 9, Math.min(y0, y1) - 6, Math.max(x0, x1) + 9, Math.max(y0, y1) + 6]; if (!hit(b, r)) continue
        const n = Math.max(1, Math.ceil(Math.hypot(x1 - x0, y1 - y0) / 4))
        for (let i = 0; i <= n; i++) { const x = x0 + (x1 - x0) * i / n, y = y0 + (y1 - y0) * i / n; if (x > b[0] - 9 && x < b[2] + 9 && y > b[1] - 6 && y < b[3] + 6) return 'ทางเดินของชาวบ้าน' }
      }
      for (const s of m.solids) if (hit(b, s)) return 'ชนของที่ขยับไม่ได้'
    }
  }
  if (!firm(t)) return null
  const fence = q => q.k.startsWith('fence_'), door = free(t), front = q => [q.x - 14, q.y, q.x + 14, q.y + 16]
  for (const o of S.things) if (o !== t && firm(o)) {
    if (together(o, t) || fence(o) && fence(t)) continue
    const his = parts(o)
    for (const p of mine) for (const q of his) if (hit(p, q)) return 'ซ้อนกับ' + KINDS[o.k].name
    if (NEED[o.k] && t.k !== 'pk_table' && mine.some(p => hit(p, front(o)))) return 'บังหน้า' + KINDS[o.k].name
    if (NEED[t.k] && o.k !== 'pk_table' && his.some(p => hit(p, front(t)))) return 'ด้านหน้าโดน' + KINDS[o.k].name + 'บัง'
    for (const z of door) if (his.some(p => hit(p, z))) return z[4] + ' มี' + KINDS[o.k].name + 'ขวางอยู่'
  }
  return null
}
const gone = k => { const t = S.things.find(q => q.k === k); return !t || moved(t) }
// can a farmer still walk to every door? squares of 8 units, the farmer 16 wide
function reach(things) {
  const m = map(), w = m.w / 8, h = m.h / 8, no = cells().map(v => v === 1 || v === 2 ? 1 : 0)
  const put = ([a, b, c, d]) => { for (let y = Math.max(0, Math.ceil((b - 6) / 8)); y * 8 + 4 < d + 8 && y < h; y++) for (let x = Math.max(0, Math.floor((a - 8) / 8)); x < w && x * 8 + 4 < c + 8; x++) if (x * 8 + 4 > a - 8 && y * 8 + 4 > b - 4) no[y * w + x] = 1 }
  m.solids.forEach(put); for (const t of things) if (firm(t)) parts(t).forEach(put)
  const near = ([x, y]) => { let best = -1, far = 900; for (let j = -3; j <= 3; j++) for (let i = -3; i <= 3; i++) { const a = Math.floor(x / 8) + i, b = Math.floor(y / 8) + j, d = i * i + j * j; if (a >= 0 && b >= 0 && a < w && b < h && !no[b * w + a] && d < far) { far = d; best = b * w + a } } return best }
  const s = near(m.start), seen = new Uint8Array(w * h), q = [s]; if (s >= 0) seen[s] = 1
  while (q.length) { const c = q.pop(), x = c % w; for (const n of [x ? c - 1 : -1, x < w - 1 ? c + 1 : -1, c - w, c + w]) if (n >= 0 && n < w * h && !no[n] && !seen[n]) { seen[n] = 1; q.push(n) } }
  const goals = Object.entries(m.goals); for (const t of things) { const q = KINDS[t.k].goal; if (q) goals.push([q[0], [t.x + q[1], t.y + q[2]]]) }
  return goals.filter(([, p]) => { const n = near(p); return n < 0 || !seen[n] }).map(q => q[0])
}
function check() {
  const g = cells(); problems = new Map(); for (const t of S.things) { const w = wrong(t, g); if (w) problems.set(t.i, w) }
  shut = reach(S.things)
}

// ---------- drawing
const tint = (rgb, draw) => { const c = document.createElement('canvas'); c.width = c.height = 128; const g = c.getContext('2d'), r = g.createRadialGradient(64, 64, 0, 64, 64, 64); draw(r, rgb); g.fillStyle = r; g.fillRect(0, 0, 128, 128); return c }
const ease = (r, f) => { for (let i = 0; i <= 12; i++) r.addColorStop(i / 12, f(i / 12)) }
// the shade painted into the ground, as the game's own painter makes it: k = 1.35, full until .45
const SHADE = tint(null, r => ease(r, u => { const d = u * 1.35, q = Math.min(1, Math.max(0, (1.35 - d) / .9)), v = .30 * q * q * (3 - 2 * q); return `rgb(${255 * (1 - v)},${255 * (1 - .82 * v)},${255 * (1 - .62 * v)})` }))
let FOOT, POOL, HEAD, PANE // the game's own soft glow in the colours it gives it
function glows() { const make = rgb => { const s = SP.glow, c = document.createElement('canvas'); c.width = c.height = 128; const g = c.getContext('2d'); g.drawImage(atlas, s[0], s[1], s[2], s[3], 0, 0, 128, 128); g.globalCompositeOperation = 'source-in'; g.fillStyle = `rgb(${rgb})`; g.fillRect(0, 0, 128, 128); return c }; FOOT = make('40,50,40'); POOL = make('255,186,96'); HEAD = make('255,226,150'); PANE = make('255,208,120') }
function pic(g, k, x, y, f) { const s = SP[k]; if (f) { g.save(); g.translate(x, y); g.scale(-1, 1); g.drawImage(atlas, s[0], s[1], s[2], s[3], s[4] / 2, s[5] / 2, s[2] / 2, s[3] / 2); g.restore() } else g.drawImage(atlas, s[0], s[1], s[2], s[3], x + s[4] / 2, y + s[5] / 2, s[2] / 2, s[3] / 2) }
const casts = {}
function cast(i, [x0, y0, x1, y1, a, sk]) { // the slanting shade of a house, as the game's painter makes it
  if (casts[i]) return casts[i]; const w = x1 - x0 + sk + 60, h = y1 - y0 + 60, c = document.createElement('canvas'); c.width = w; c.height = h; const g = c.getContext('2d'), p = g.createImageData(w, h), r = 11
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) { const Y = y - 30 + y0, X = x - 30 + x0 - Math.min(1, Math.max(0, (Y - y0) / (y1 - y0))) * sk, qx = Math.abs(X - (x0 + x1) / 2) - (x1 - x0) / 2 + r, qy = Math.abs(Y - (y0 + y1) / 2) - (y1 - y0) / 2 + r, d = Math.hypot(Math.max(qx, 0), Math.max(qy, 0)) + Math.min(Math.max(qx, qy), 0) - r, t = Math.min(1, Math.max(0, (6 - d) / 15)), v = a * t * t * (3 - 2 * t), o = (y * w + x) * 4; p.data[o] = 255 * (1 - v); p.data[o + 1] = 255 * (1 - .82 * v); p.data[o + 2] = 255 * (1 - .62 * v); p.data[o + 3] = 255 }
  g.putImageData(p, 0, 0); return casts[i] = c
}
function shade(g, t) { // long soft shade to the right, on the ground
  const K = KINDS[t.k], k = 1.35; (K.box || []).forEach((b, n) => g.drawImage(cast(t.k + n, b), t.x + b[0] - 30, t.y + b[1] - 30))
  for (const [x, y, a, b, v] of K.shade || []) { g.globalAlpha = v / .3; g.drawImage(SHADE, t.x + (t.f ? 12 - x : x) - a * k, t.y + y - b * k, a * k * 2, b * k * 2) } g.globalAlpha = 1
  const c = K.cast, one = (x, y, a, b) => { const k = 1.35; g.drawImage(SHADE, x + a * .16 - a * k, y - b * .3 - b * k, a * k * 2, b * k * 2) }
  if (t.k === 'pk_frame') { one(t.x - 63, t.y, 23, 5); one(t.x + 63, t.y, 23, 5); one(t.x - 24, t.y - 3, 20, 4); one(t.x + 24, t.y - 3, 20, 4) } else if (c[0]) one(t.x, t.y, c[0], c[1])
}
function foot(g, k, x, y, f) { // the dark line where a thing touches the ground
  for (const q of F.feet[k] || []) { const a = f ? -q[1] : q[0], b = f ? -q[0] : q[1], w = b - a
    if (w < 66 || k.startsWith('land/')) { const v = w * 1.3 + 18, m = y + q[2] - Math.min(6, Math.max(1, w * .12)); g.drawImage(FOOT, x + (a + b) / 2 - v / 2, m - v * .2, v, v * .4) }
    else { const X = x + a - 7, Y = y + q[2] - 10, n = 8.5; g.drawImage(FOOT, 0, 0, 64, 128, X, Y, n, 17); g.drawImage(FOOT, 63, 0, 2, 128, X + n, Y, w + 14 - 2 * n, 17); g.drawImage(FOOT, 64, 0, 64, 128, X + w + 14 - n, Y, n, 17) } }
}
// a new way from a door that has moved to the nearest way there is. Only a sketch: the real ground is painted when it goes into the game
const onRoad = (x, y) => { let best = [1e9, 0, 0]; for (const [a, b, c, d, r] of map().roads || []) { const u = c - a, v = d - b, k = Math.min(1, Math.max(0, ((x - a) * u + (y - b) * v) / (u * u + v * v || 1))), X = a + u * k, Y = b + v * k, l = Math.hypot(x - X, y - Y) - r; if (l < best[0]) best = [l, X, Y] } return best }
function newWays() {
  const out = []; for (const t of S.things) { const k = KINDS[t.k]; if (!k.door || !(map().roads || []).length || !moved(t)) continue
    for (const [dx, dy, vx, vy, r] of k.door) { const D = [t.x + dx, t.y + dy]; if (onRoad(...D)[0] < 0) continue
      const A = [D[0] + vx * (r + 6), D[1] + vy * (r + 6)], [l, X, Y] = onRoad(...A), l0 = [D, A], b = box(t)
      if (l > 0) { if (vy) { if (Y < t.y && X > b[0] - r && X < b[2] + r) { const e = X < t.x ? b[0] - r - 8 : b[2] + r + 8; l0.push([e, A[1]], [e, Y]) } else l0.push([X, A[1]]) } else l0.push([A[0], Y]) } l0.push([X, Y]); out.push([l0, r]) } }
  return out
}
let paved = {}
function pave(g, ways) { // painted once for one arrangement of doors, then only laid down
  const id = S.map + JSON.stringify(ways); if (paved.id !== id) { const all = ways.flatMap(w => w[0]), x0 = Math.floor(Math.min(...all.map(p => p[0])) - 60), y0 = Math.floor(Math.min(...all.map(p => p[1])) - 60), c = document.createElement('canvas'); c.width = 2 * (Math.max(...all.map(p => p[0])) + 60 - x0); c.height = 2 * (Math.max(...all.map(p => p[1])) + 60 - y0); const q = c.getContext('2d'); q.setTransform(2, 0, 0, 2, -2 * x0, -2 * y0); paint(q, ways); paved = {id, c, x0, y0} }
  g.drawImage(paved.c, paved.x0, paved.y0, paved.c.width / 2, paved.c.height / 2)
}
function paint(g, ways) {
  const stone = map().road === 'stone', s = SP[stone ? 'tex_stone' : 'tex_earth'], dots = []
  for (const [l, r] of ways) for (let i = 1; i < l.length; i++) { const [a, b] = l[i - 1], [c, d] = l[i], n = Math.max(1, Math.ceil(Math.hypot(c - a, d - b) / 4)); for (let j = 0; j <= n; j++) { const x = a + (c - a) * j / n, y = b + (d - b) * j / n; dots.push([x, y, r + 1.6 * Math.sin(x / 13 + y / 17) + 1.1 * Math.sin(x / 5 - y / 7)]) } }
  const blob = (e, fill) => { g.fillStyle = fill; for (const [x, y, r] of dots) { g.beginPath(); g.arc(x, y, r + e, 0, 7); g.fill() } }
  for (const [n0, col] of [[0, '#4f8726'], [1, '#86b83a']]) { g.strokeStyle = col; g.lineWidth = 1.7; g.beginPath(); for (const [x, y, r] of dots) for (let n = 0; n < 7; n++) { const a = (x * 7.3 + y * 3.1 + n * .9 + n0 * 1.7) % 6.283, c = Math.cos(a), d = Math.sin(a), R = r + 4; g.moveTo(x + c * R, y + d * R); g.lineTo(x + c * (R + 4) + (n % 3) - 1, y + d * (R + 3.5) - 2) } g.stroke() }
  blob(5, '#7d5426'); blob(3.4, '#a4672f'); blob(1.2, stone ? '#94806a' : '#bf7f36')
  // the ways that are there already keep their own look
  const cutOut = e => { g.globalCompositeOperation = 'destination-out'; g.lineCap = 'round'; for (const [a, b, c, d, r] of map().roads) { g.lineWidth = 2 * (r - e); g.beginPath(); g.moveTo(a, b); g.lineTo(c, d); g.stroke() } g.globalCompositeOperation = 'source-over' }
  cutOut(1); const c = document.createElement('canvas'); c.width = s[2]; c.height = s[3]; c.getContext('2d').drawImage(atlas, s[0], s[1], s[2], s[3], 0, 0, s[2], s[3])
  const p = g.createPattern(c, 'repeat'); p.setTransform(new DOMMatrix([.5, 0, 0, .5, 0, 0])); blob(0, p); cutOut(9)
}
const pieces = t => [{k: t.k, x: t.x, y: t.y, f: t.f, t, z: KINDS[t.k] && KINDS[t.k].flat ? t.y - 1e4 : t.y + ((KINDS[t.k] || {}).z || 0)}, ...((KINDS[t.k] || {}).parts || []).map(([k, x, y, z]) => ({k, x: t.x + (t.f ? -x : x), y: t.y + y, f: t.f, t, z: t.y + (z === undefined ? y : z)}))]
const layers = () => [...map().fixed.map(([k, x, y, f]) => ({k, x, y, f, t: null, z: y})), ...S.things.flatMap(pieces)].map((q, n) => (q.n = n, q)).sort((a, b) => a.z - b.z || a.n - b.n)
function world(g, o) { // everything of a map; g is already moved and scaled
  g.drawImage(pics[S.map], 0, 0, map().w, map().h)
  for (const t of S.things) { const w = KINDS[t.k].way; if (w && moved(t)) pic(g, w, ...map().patches[w], 0) }
  const nw = newWays(); if (nw.length) pave(g, nw)
  const all = layers(), low = all.filter(q => q.z < -5000), high = all.filter(q => q.z >= -5000)
  for (const q of low) pic(g, q.k, q.x, q.y, q.f)
  g.globalCompositeOperation = 'multiply'; for (const t of S.things) shade(g, t); g.globalCompositeOperation = 'source-over'
  g.globalAlpha = .6; for (const q of high) foot(g, q.k, q.x, q.y, q.f); g.globalAlpha = 1
  for (const q of high) {
    pic(g, q.k, q.x, q.y, q.f)
    if (q.k === 'pk_frame') for (const d of [-24, 24]) pic(g, 'pk_seat', q.x + d, q.y - 9, 0)
  }
  if (o.night) { // 21:00 in the game: its own colour, and its lamps
    g.fillStyle = 'rgba(51,31,165,.48)'; g.fillRect(0, 0, map().w, map().h)
    const lamp = (p, x, y, w, h, a) => { g.globalAlpha = Math.min(1, a * .75); g.drawImage(p, x - w / 2, y - h / 2, w, h) }
    for (const t of high) {
      if (t.k === 'lamp') { lamp(POOL, t.x, t.y - 12, 220, 150, .5); lamp(HEAD, t.x, t.y - 52, 64, 64, 1.15) }
      for (const q of F.glow[t.k] || []) lamp(PANE, t.x + q[0], t.y + q[1], q[2], q[2], q[3])
    }
    g.globalAlpha = 1
  }
}
function draw() {
  dirty = false; if (!atlas || !pics[S.map]) return
  const c = S.cam, z = c.z * dpr
  cx.setTransform(1, 0, 0, 1, 0, 0); cx.fillStyle = '#3f6a2a'; cx.fillRect(0, 0, cv.width, cv.height)
  cx.setTransform(z, 0, 0, z, cv.width / 2 - c.x * z, cv.height / 2 - c.y * z); cx.imageSmoothingEnabled = z < 4; cx.imageSmoothingQuality = 'high'
  world(cx, S); const px = 1 / c.z
  if (S.zones || (drag && drag.t && drag.moved)) {
    cx.fillStyle = 'rgba(214,44,32,.34)'; for (const q of [...map().zones, ...S.things.filter(t => !S.all.has(t.i)).flatMap(free)]) cx.fillRect(q[0], q[1], q[2] - q[0], q[3] - q[1])
    cx.strokeStyle = 'rgba(214,44,32,.34)'; cx.lineWidth = 18; cx.lineCap = 'butt'; for (const q of map().ways || []) { if (q[4] && gone(q[4])) continue; cx.beginPath(); cx.moveTo(q[0], q[1]); cx.lineTo(q[2], q[3]); cx.stroke() }
  }
  for (const t of S.things) { const bad = problems.has(t.i), sel = S.all.has(t.i); if (!bad && !sel) continue
    const s = SP[t.k], x = t.x + (t.f ? -s[4] - s[2] : s[4]) / 2; cx.strokeStyle = bad ? '#ff2a1a' : '#fff'; cx.lineWidth = 3 * px; cx.setLineDash(bad ? [] : [7 * px, 4 * px]); cx.strokeRect(x - 3, t.y + s[5] / 2 - 3, s[2] / 2 + 6, s[3] / 2 + 6); cx.setLineDash([]) }
  if (drag && drag.box) { const [a, b, c2, d] = drag.box; cx.strokeStyle = '#fff'; cx.fillStyle = 'rgba(255,255,255,.18)'; cx.lineWidth = 2 * px; cx.setLineDash([7 * px, 4 * px]); cx.fillRect(a, b, c2 - a, d - b); cx.strokeRect(a, b, c2 - a, d - b); cx.setLineDash([]) }
  if (S.screen) { const w = W < 700 ? 960 : 1143, h = W < 700 ? 540 : 603; cx.strokeStyle = '#ffe14d'; cx.lineWidth = 3 * px; cx.strokeRect(c.x - w / 2, c.y - h / 2, w, h) }
}
const redraw = () => { if (!dirty) { dirty = true; requestAnimationFrame(draw) } }
function clampCam() { const c = S.cam, m = map(), min = Math.min(W / m.w, H / m.h) * .95; c.z = Math.min(4, Math.max(min, c.z)); c.x = Math.min(m.w, Math.max(0, c.x)); c.y = Math.min(m.h, Math.max(0, c.y)) }
function fit() { const m = map(); S.cam = {x: m.w / 2, y: m.h / 2, z: Math.min(W / m.w, H / m.h)}; clampCam(); redraw() }
function home() { const m = map(), p = {town:[704, 600], farm:[1560, 620], beach:[800, 460]}[S.map]; S.cam = {x: p[0], y: p[1], z: Math.max(Math.min(W / m.w, H / m.h), W < 700 ? .62 : .8)}; clampCam(); redraw() }
function size() { const r = $('main').getBoundingClientRect(); W = r.width; H = r.height; dpr = Math.min(2, window.devicePixelRatio || 1); cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr); dirty = false; redraw() }
const at = e => { const r = cv.getBoundingClientRect(), c = S.cam; return [(e.clientX - r.left - W / 2) / c.z + c.x, (e.clientY - r.top - H / 2) / c.z + c.y] }
function zoom(f, sx = W / 2, sy = H / 2) { const c = S.cam, x = (sx - W / 2) / c.z + c.x, y = (sy - H / 2) / c.z + c.y; c.z *= f; clampCam(); c.x = x - (sx - W / 2) / c.z; c.y = y - (sy - H / 2) / c.z; clampCam(); redraw() }

// ---------- finding what lies under the finger: a dot of the picture itself first, then its box
function solidAt(k, x, y, f) { const s = SP[k]; let u = Math.round(x * 2) - s[4], v = Math.round(y * 2) - s[5]; if (f) u = Math.round(-x * 2) - s[4]; return u >= 0 && v >= 0 && u < s[2] && v < s[3] && shapes[(s[1] + v) * atlas.width + s[0] + u] > 60 }
function find(x, y, touch) {
  const l = layers().filter(q => q.t).reverse(), cur = sel(); if (cur && S.all.size === 1 && !big(cur) && near(cur, x, y, 4)) return cur
  const q = l.find(q => solidAt(q.k, x - q.x, y - q.y, q.f)), n = q && !big(q.t) ? null : S.things.filter(t => !big(t) && !KINDS[t.k].flat).sort((a, b) => b.y - a.y).find(t => near(t, x, y, (touch ? 10 : 3) / S.cam.z))
  return n || (q ? q.t : null)
}
// what cannot be moved says why
function locked(x, y) {
  if (x < 0 || y < 0 || x >= map().w || y >= map().h) return ''
  if (map().fixed.some(([k, a, b, f]) => solidAt(k, x - a, y - b, f))) return 'ก้อนหิน ขอนไม้ และผลึกตรงนี้ขยับไม่ได้ เพราะเป็นทางเข้าลานลับที่เจาะไว้ในแนวป่า'
  const q = map().grid[Math.floor(y / 8)][Math.floor(x / 8)]
  if (q === '2') return {town: 'แม่น้ำขยับไม่ได้ เพราะไหลต่อจากหน้าผาลงไปถึงชายหาด', farm: 'บ่อน้ำกับท่าน้ำขยับไม่ได้ เพราะที่ตกปลาและที่ตักน้ำผูกกับขอบบ่อ', beach: 'ทะเลกับแม่น้ำขยับไม่ได้ เพราะเป็นรูปของแผนที่'}[S.map]
  if (q === '1') return 'ขอบป่า หน้าผา และริมน้ำขยับไม่ได้ เพราะเป็นขอบของแผนที่ที่กันไม่ให้เดินออกไป'
  return onRoad(x, y)[0] < 0 ? 'ลานกับถนนใหญ่ขยับไม่ได้ เพราะเป็นทางเข้าออกแผนที่ ส่วนทางเข้าบ้านจะตามบ้านไปเอง' : ''
}
const near = (t, x, y, p) => { const s = SP[t.k], a = t.x + (t.f ? -s[4] - s[2] : s[4]) / 2, b = t.y + s[5] / 2; return x > a - p && x < a + s[2] / 2 + p && y > b - p && y < b + s[3] / 2 + p }

// ---------- changes
function changed(before) { S.undo.push(before); if (S.undo.length > 200) S.undo.shift(); S.redo = []; after() }
function after() { check(); ui(); redraw(); store() }
function edit(fn) { const b = copy(S.things); fn(); if (!same(b, S.things)) changed(b) }
let serial = 0; const fresh = () => 'n' + Date.now().toString(36) + (serial++).toString(36)
function add(k, x, y) { const t = {i: fresh(), k, x: Math.round(x), y: Math.round(y), f: 0}; S.things.push(t); choose(t); return t }
// a barn takes its yard along, a pier its platform
function choose(t, more) {
  if (!more) S.all = new Set(); S.tip = ''; if (!t) { S.sel = null; return }
  S.sel = t.i; S.all.add(t.i); const g = KINDS[t.k].gang; if (g) for (const q of S.things) if (g.includes(q.k) && Math.abs(q.x - t.x) < 330 && Math.abs(q.y - t.y) < 260) S.all.add(q.i)
}
function unchoose(t) { S.all.delete(t.i); if (S.sel === t.i) S.sel = [...S.all].pop() || null }
const chosen = () => S.things.filter(t => S.all.has(t.i))
// a bridge runs along its river, the cave along its rock
function onRail(t) { const l = KINDS[t.k].rail; if (!l) return
  const w = first(t.i), c = Math.abs(l[0][0] - l[l.length - 1][0]) > Math.abs(l[0][1] - l[l.length - 1][1]) ? 0 : 1, v = Math.min(l[l.length - 1][c], Math.max(l[0][c], c ? t.y : t.x)), i = Math.max(1, l.findIndex(q => q[c] >= v)), a = l[i - 1], b = l[i], k = (v - a[c]) / (b[c] - a[c]), o = Math.round(a[1 - c] + (b[1 - c] - a[1 - c]) * k); if (c) { t.y = v; t.x = o } else { t.x = v; t.y = o } if (w && Math.abs(t.x - w[2]) < 3 && Math.abs(t.y - w[3]) < 3) { t.x = w[2]; t.y = w[3] } }
const sel = () => S.things.find(t => t.i === S.sel)
function step(from, to) { if (!from.length) return; to.push(copy(S.things)); S.things = from.pop(); S.all = new Set([...S.all].filter(i => S.things.some(t => t.i === i))); if (!sel()) S.sel = [...S.all].pop() || null; after() }

const fingers = new Map(); let pinch = null
cv.addEventListener('pointerdown', e => {
  cv.focus({preventScroll: true}); try { cv.setPointerCapture(e.pointerId) } catch {}
  fingers.set(e.pointerId, [e.clientX, e.clientY])
  if (fingers.size === 2) { if (drag && drag.t && drag.moved) { S.things = drag.before; check(); ui() } drag = null; const [a, b] = [...fingers.values()]; pinch = {d: Math.hypot(a[0] - b[0], a[1] - b[1]), x: (a[0] + b[0]) / 2, y: (a[1] + b[1]) / 2}; redraw(); return }
  const [x, y] = at(e), touch = e.pointerType === 'touch', t = find(x, y, touch), more = S.multi || e.shiftKey, had = t && S.all.has(t.i)
  const pan = {sx: e.clientX, sy: e.clientY, cx: S.cam.x, cy: S.cam.y}
  if (t && touch && big(t) && !had && !more) drag = {...pan, tap: t} // a finger on a house still moves the view; touched once, the house can be dragged
  else if (t) { if (!had) choose(t, more); drag = {t, x, y, before: copy(S.things), sx: e.clientX, sy: e.clientY, had, more}; ui() }
  else drag = more ? {sx: e.clientX, sy: e.clientY, x, y, mark: true} : pan
  redraw()
})
function carry(dx, dy) { for (const t of chosen()) { const o = drag.before.find(q => q.i === t.i); if (!o) continue; t.x = Math.round(Math.min(map().w, Math.max(0, o.x + dx))); t.y = Math.round(Math.min(map().h, Math.max(0, o.y + dy))); onRail(t) } }
function move(e) {
  if (fingers.has(e.pointerId)) fingers.set(e.pointerId, [e.clientX, e.clientY])
  if (pinch && fingers.size === 2) { const [a, b] = [...fingers.values()], d = Math.hypot(a[0] - b[0], a[1] - b[1]), x = (a[0] + b[0]) / 2, y = (a[1] + b[1]) / 2, r = cv.getBoundingClientRect(); S.cam.x -= (x - pinch.x) / S.cam.z; S.cam.y -= (y - pinch.y) / S.cam.z; zoom(d / pinch.d, x - r.left, y - r.top); pinch = {d, x, y}; return }
  if (!drag) return
  if (!drag.moved && Math.hypot(e.clientX - drag.sx, e.clientY - drag.sy) < 5) return
  drag.moved = true
  if (drag.tray) { const [x, y] = at(e); drag.t.x = Math.round(Math.min(map().w, Math.max(0, x))); drag.t.y = Math.round(Math.min(map().h, Math.max(0, y + drag.dy))) }
  else if (drag.t) { const [x, y] = at(e); carry(x - drag.x, y - drag.y) }
  if (drag.t) { drag.g = drag.g || cells(S.all); for (const t of chosen()) { const w = wrong(t, drag.g); problems.delete(t.i); if (w) problems.set(t.i, w) } card() }
  else if (drag.mark) { const [x, y] = at(e); drag.box = [Math.min(x, drag.x), Math.min(y, drag.y), Math.max(x, drag.x), Math.max(y, drag.y)] }
  else { S.cam.x = drag.cx - (e.clientX - drag.sx) / S.cam.z; S.cam.y = drag.cy - (e.clientY - drag.sy) / S.cam.z; clampCam() }
  redraw()
}
cv.addEventListener('pointermove', e => { if (drag || pinch) move(e); else if (e.pointerType === 'mouse') cv.style.cursor = atlas && find(...at(e)) ? 'move' : 'grab' })
function up(e, stop) {
  fingers.delete(e.pointerId); if (fingers.size < 2) pinch = null
  const d = drag; drag = null; if (!d) return
  if (d.t) {
    if (stop) { S.things = d.before; after() } else if (d.moved) { if (!same(d.before, S.things)) changed(d.before) }
    else if (d.had) { if (d.more) unchoose(d.t); else if (S.all.size > 1 && !KINDS[d.t.k].gang) choose(d.t); ui() }
  } else if (stop) {} else if (d.mark) { if (d.box) { for (const t of S.things) { const s = SP[t.k], x = t.x, y = t.y + s[5] / 4; if (!KINDS[t.k].gang && x > d.box[0] && x < d.box[2] && y > d.box[1] && y < d.box[3]) choose(t, true) } } ui() }
  else if (!d.moved) { choose(d.tap || null); if (!d.tap) S.tip = locked(...at(e)); ui() }
  redraw()
}
cv.addEventListener('pointerup', e => up(e)); cv.addEventListener('pointercancel', e => up(e, true))
cv.addEventListener('wheel', e => { e.preventDefault(); const r = cv.getBoundingClientRect(); zoom(Math.exp(-e.deltaY * (e.ctrlKey ? .01 : .0015)), e.clientX - r.left, e.clientY - r.top) }, {passive: false})
addEventListener('keydown', e => {
  if (!$('ask').hidden) { if (e.key === 'Escape') $('ask').hidden = true; return }
  if ((e.ctrlKey || e.metaKey) && e.code === 'KeyZ') { e.preventDefault(); e.shiftKey ? step(S.redo, S.undo) : step(S.undo, S.redo); return }
  if ((e.ctrlKey || e.metaKey) && e.code === 'KeyY') { e.preventDefault(); step(S.redo, S.undo); return }
  if (document.activeElement && /SELECT|TEXTAREA/.test(document.activeElement.tagName) || e.ctrlKey || e.metaKey || e.altKey) return
  const m = KEYS[e.code]
  if (m && e.shiftKey && S.all.size) { e.preventDefault(); held.clear(); edit(() => { for (const t of chosen()) { t.x += m[0]; t.y += m[1]; onRail(t) } }) }
  else if (m) { e.preventDefault(); if (!held.has(e.code)) { held.add(e.code); if (!gliding) { gliding = performance.now(); requestAnimationFrame(glide) } } }
  if (e.key === 'Delete' || e.key === 'Backspace') { if (S.all.size) { e.preventDefault(); remove() } }
  if (e.key === 'Escape') { choose(null); S.multi = false; ui(); redraw() }
})
// the arrows and WASD look round, evenly while they are held
const KEYS = {ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1], KeyA: [-1, 0], KeyD: [1, 0], KeyW: [0, -1], KeyS: [0, 1]}, held = new Set(); let gliding = 0, pace = 0
function glide(now) {
  let x = 0, y = 0; for (const c of held) { x += KEYS[c][0]; y += KEYS[c][1] }
  if (!held.size) { gliding = 0; pace = 0; return }
  const dt = Math.min(50, Math.max(1, now - gliding)); gliding = now; pace = Math.min(1, pace + dt / 160); const l = Math.hypot(x, y) || 1, v = 720 * pace * dt / 1000 / S.cam.z
  S.cam.x += x / l * v; S.cam.y += y / l * v; clampCam(); redraw(); requestAnimationFrame(glide)
}
addEventListener('keyup', e => held.delete(e.code)); addEventListener('blur', () => held.clear()); document.addEventListener('visibilitychange', () => held.clear())
function remove() { if (chosen().some(t => !KINDS[t.k].one)) edit(() => { S.things = S.things.filter(t => !S.all.has(t.i) || KINDS[t.k].one); choose(null) }) }
function twin() { edit(() => { const l = chosen().filter(t => !KINDS[t.k].one), d = l.length > 1 ? 40 : Math.max(40, (KINDS[l[0].k].boxes ? 26 : KINDS[l[0].k].solid[0]) + 12); choose(null); for (const t of l) { const n = {...t, i: fresh(), x: t.x + d}; delete n.why; S.things.push(n); choose(n, true) } }) }

// ---------- the panel of the chosen thing, the tray, the buttons
const el = (tag, o = {}, ...kids) => { const n = Object.assign(document.createElement(tag), o); n.append(...kids); return n }
function card() {
  const t = sel(), c = $('card'); c.hidden = !t && !shut.length && !S.tip; if (c.hidden) return
  c.replaceChildren()
  if (shut.length) c.append(el('p', {className: 'bad', textContent: 'ของที่วางปิดทางไป ' + shut.join(', ')}))
  if (!t) { if (S.tip) c.append(el('p', {textContent: S.tip})); return }
  const b = (id, txt, fn, off) => { const n = el('button', {id, textContent: txt, disabled: !!off}); n.addEventListener('click', fn); return n }, close = b('shut', 'ปิด', () => { choose(null); ui(); redraw() })
  if (S.all.size > 1) {
    const l = chosen(), g = l.find(q => KINDS[q.k].gang), n = l.filter(q => problems.has(q.i)), can = l.some(q => !KINDS[q.k].one)
    c.append(el('p', {}, el('b', {textContent: (g ? KINDS[g.k].name + 'และของที่ไปด้วยกัน ' : 'เลือกไว้ ') + l.length + ' ชิ้น'})))
    if (n.length) c.append(el('p', {className: 'bad', textContent: `วางตรงนี้ไม่ได้ ${n.length} ชิ้น: ` + problems.get(n[0].i)})); else c.append(el('p', {textContent: 'ลากชิ้นไหนก็ได้ ทั้งหมดจะขยับไปพร้อมกัน'}))
    c.append(el('div', {className: 'row'}, b('twin', 'เพิ่มอีกชุด', twin, !can), b('del', 'ลบ', remove, !can), close)); return
  }
  const bad = problems.get(t.i), k = KINDS[t.k]
  c.append(el('p', {}, el('b', {textContent: k.name})))
  if (bad) c.append(el('p', {className: 'bad', textContent: 'วางตรงนี้ไม่ได้: ' + bad}))
  else if (t.why) c.append(el('p', {textContent: t.why}))
  if (k.door && moved(t)) c.append(el('p', {textContent: 'ทางเดินใหม่ที่เห็นเป็นภาพร่าง ในเกมจะวาดพื้นใหม่ให้เนียน และชาวบ้านจะเดินตามทางใหม่'}))
  else if (k.tell) c.append(el('p', {textContent: k.tell}))
  else if (k.one) c.append(el('p', {textContent: 'ชิ้นนี้ย้ายได้ แต่ลบหรือเพิ่มไม่ได้ เพราะเกมต้องใช้'}))
  if (S.map === 'farm' && !bad && firm(t)) { const b = box(t), r = Math.floor((b[3] - 9) / 32), q = Math.floor(t.x / 32); if (map().dig[r] && map().dig[r][q] === '1') c.append(el('p', {textContent: 'ตรงนี้เป็นดินปลูกได้ วางแล้วจะปลูกผักช่องนี้ไม่ได้'})) }
  c.append(el('div', {className: 'row'}, b('flip', 'กลับด้าน', () => edit(() => { t.f = t.f ? 0 : 1 }), k.big || k.group === 'big'), b('twin', 'เพิ่มอีกชิ้น', twin, k.one), b('del', 'ลบ', remove, k.one), close))
}
function count() {
  const was = new Map(map().things.map(q => [q[0], q])); let mv = 0, nw = 0, n = 0
  for (const t of S.things) { const w = was.get(t.i); if (!w) nw++; else { n++; if (w[2] !== t.x || w[3] !== t.y || !!w[4] !== !!t.f) mv++ } }
  return {mv, nw, rm: was.size - n}
}
function ui() {
  for (const b of $('maps').children) b.setAttribute('aria-pressed', b.dataset.map === S.map)
  for (const k of ['multi', 'zones', 'night', 'screen']) $(k).setAttribute('aria-pressed', S[k])
  $('undo').disabled = !S.undo.length; $('redo').disabled = !S.redo.length; $('plan').value = S.plan
  card(); status()
}
function tray() {
  $('groups').replaceChildren(...Object.entries(GROUPS).filter(([g]) => Object.values(KINDS).some(k => k.group === g && !k.one && !k.hide)).map(([g, name]) => { const b = el('button', {id: 'g-' + g, textContent: name}); b.setAttribute('aria-pressed', g === S.group); b.addEventListener('click', () => { S.group = g; tray() }); return b }))
  $('tray').scrollLeft = 0
  $('tray').replaceChildren(...Object.entries(KINDS).filter(([, k]) => k.group === S.group && !k.one && !k.hide).map(([k, v]) => {
    const s = SP[k], c = el('canvas', {width: 128, height: 112}), g = c.getContext('2d'), z = Math.min(1, 120 / s[2], 108 / s[3]); c.style.cssText = 'width:64px;height:56px'
    if (atlas) g.drawImage(atlas, s[0], s[1], s[2], s[3], 64 - s[2] * z / 2, 110 - s[3] * z, s[2] * z, s[3] * z)
    const b = el('button', {id: 'add-' + k.replace(/\W/g, '-')}, c, el('span', {textContent: v.name})); let from = null
    b.addEventListener('pointerdown', e => { from = [e.clientX, e.clientY] })
    b.addEventListener('pointermove', e => { // dragged out of the tray onto the map
      if (!from || drag || Math.hypot(e.clientX - from[0], e.clientY - from[1]) < 12) return
      const r = cv.getBoundingClientRect(); if (e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom) { try { b.setPointerCapture(e.pointerId) } catch {} return }
      const before = copy(S.things), [x, y] = at(e), t = add(k, x, y + s[3] / 4); drag = {t, dx: 0, dy: s[3] / 4, before, moved: true, sx: e.clientX, sy: e.clientY, tray: true}; ui(); redraw()
    })
    b.addEventListener('pointermove', e => { if (drag && drag.tray) move(e) })
    const end = stop => e => { from = null; if (drag && drag.tray) { b.dataset.no = 1; up(e, stop); setTimeout(() => delete b.dataset.no, 60) } }
    b.addEventListener('pointerup', end(false)); b.addEventListener('pointercancel', end(true))
    b.addEventListener('click', () => { if (!b.dataset.no) edit(() => { let x = S.cam.x, y = S.cam.y; const t = add(k, x, y); for (let n = 1; n < 60 && wrong(t); n++) { t.x = Math.round(x + Math.cos(n * 2.4) * n * 7); t.y = Math.round(y + Math.sin(n * 2.4) * n * 5) } if (wrong(t)) { t.x = Math.round(x); t.y = Math.round(y) } }) })
    return b
  }))
}
function ask(title, text, buttons, area) {
  $('askt').textContent = title; $('askp').textContent = text; $('askx').hidden = !area; $('askx').value = area || ''
  $('askb').replaceChildren(...buttons.map(([t, fn]) => { const b = el('button', {textContent: t}); b.addEventListener('click', () => { if (fn && fn(b) === 'stay') return; $('ask').hidden = true; cv.focus() }); return b })); $('ask').hidden = false; $('askb').firstChild.focus()
}
for (const k of ['multi', 'zones', 'night', 'screen']) $(k).addEventListener('click', () => { S[k] = !S[k]; ui(); redraw() })
$('undo').addEventListener('click', () => step(S.undo, S.redo)); $('redo').addEventListener('click', () => step(S.redo, S.undo))
$('in').addEventListener('click', () => zoom(1.35)); $('out').addEventListener('click', () => zoom(1 / 1.35)); $('fit').addEventListener('click', fit)
$('reset').addEventListener('click', () => ask('คืนของทั้งหมดกลับที่เดิมไหม', 'ของในแผนที่นี้จะกลับไปอยู่ตรงที่เริ่ม กดย้อนกลับทีหลังได้', [['คืนของเดิม', () => edit(() => { S.things = start(S.map, S.plan); choose(null) })], ['ยกเลิก']]))
$('maps').addEventListener('click', e => { const b = e.target.closest('button'); if (b && b.dataset.map !== S.map) open(b.dataset.map, S.plan) })
$('plan').addEventListener('change', e => { open(S.map, e.target.value); cv.focus() })
$('help').addEventListener('click', () => ask('วิธีใช้', HELP, [['ตกลง']]))
const HELP = matchMedia('(pointer:coarse)').matches ? 'เลื่อนแผนที่: ลากพื้นว่างด้วยนิ้วเดียว\nซูม: สองนิ้ว\nขยับของ: แตะค้างแล้วลาก\nขยับบ้านหรือของใหญ่: แตะหนึ่งครั้งให้มีกรอบ แล้วค่อยลาก\nขยับหลายชิ้น: กด “เลือกหลายชิ้น” แล้วแตะทีละชิ้น หรือลากกรอบคลุม จากนั้นลากชิ้นที่เลือก' : 'เลื่อนกล้อง: กดลูกศรหรือ W A S D ค้าง หรือลากพื้นว่าง\nซูม: ล้อเมาส์\nขยับของ บ้าน และร้าน: ลากได้เลย\nขยับทีละนิด: เลือกชิ้นนั้น แล้วกด Shift กับลูกศร\nเลือกหลายชิ้น: กด Shift แล้วคลิกทีละชิ้น หรือกด Shift แล้วลากกรอบคลุม\nลบ: ปุ่ม Delete   ย้อนกลับ: Ctrl Z'

// ---------- keeping: in the page's database, and in this browser until it has arrived there
const local = { get(k) { try { return JSON.parse(localStorage.getItem('farm-' + k)) } catch { return null } }, set(k, v) { try { localStorage.setItem('farm-' + k, JSON.stringify(v)); return true } catch { return false } } }
const plain = (m, p, things) => ({v: 2, map: m, plan: p, at: new Date().toISOString(), things: things.map(({i, k, x, y, f}) => ({i, k, x, y, f: f ? 1 : 0}))})
let queue = new Map(), busy = false, wait = 0, fails = 0
const loaded = new Set() // only what has been read may be written: nothing stored is ever covered by a start
function status(txt) {
  const c = count(), n = c.mv + c.nw + c.rm, s = n ? [c.mv && `ย้าย ${c.mv}`, c.nw && `เพิ่ม ${c.nw}`, c.rm && `ลบ ${c.rm}`].filter(Boolean).join(' ') + ' · ' : ''
  $('save').textContent = s + (txt || (fails ? 'ยังส่งไม่ได้ เก็บไว้ในเครื่องนี้' : queue.size || busy ? 'กำลังบันทึก' : dbState === 'on' ? 'บันทึกแล้ว' : dbState === 'wait' ? 'กำลังเชื่อมที่เก็บ' : 'บันทึกในเครื่องนี้แล้ว'))
}
function store() { const k = key(), v = plain(S.map, S.plan, S.things); local.set(k, {...v, unsent: true}); queue.set(k, v); clearTimeout(wait); wait = setTimeout(send, 700); status() }
async function send() {
  if (busy || !db || !queue.size) return
  const k = [...queue.keys()].find(q => loaded.has(q)); if (!k) return
  const v = queue.get(k); queue.delete(k); busy = true; status(); let ok = false
  try { await db.doc('layouts/' + k).set(v); ok = true; fails = 0; if (!queue.has(k)) local.set(k, v) } catch (e) { fails++; if (!queue.has(k)) queue.set(k, v) }
  busy = false; status(); if (queue.size) { clearTimeout(wait); wait = setTimeout(send, ok ? 300 : Math.min(30000, 2000 * fails)) }
}
async function read(k) { // what is stored; undefined = it could not be asked
  if (!db) return undefined
  try { const s = await Promise.race([db.doc('layouts/' + k).get(), new Promise((_, no) => setTimeout(() => no(new Error('slow')), 10000))]); if (s.exists) return s.data(); return s.metadata && s.metadata.fromCache ? undefined : null } catch { return undefined }
}
const good = v => v && Array.isArray(v.things) && v.things.every(t => t && KINDS[t.k] && Number.isFinite(t.x) && Number.isFinite(t.y))
const why = (list, m, p) => { const w = new Map(start(m, p).map(t => [t.i, t])); return list.map(({i, k, x, y, f}) => { const o = w.get(i); return {i: String(i), k, x, y, f: f ? 1 : 0, ...(o && o.why && Math.hypot(o.x - x, o.y - y) < 24 ? {why: o.why} : {})} }) }
async function open(m, p, first) {
  const fresh = m !== S.map || first; S.map = m; S.plan = PLANS.some(q => q.id === p) ? p : 'now'; choose(null); S.multi = false; held.clear(); S.undo = []; S.redo = []; local.set('last', {map: m, plan: S.plan})
  const k = key(), mine = local.get(k); S.things = good(mine) ? why(full(mine, m), m, S.plan) : start(m, S.plan)
  check(); ui(); if (fresh) home(); else redraw()
  if (!pics[m]) { $('load').hidden = false; $('load').textContent = 'กำลังโหลดแผนที่'; try { pics[m] = await image(m + '.webp?v=2') } catch { $('load').textContent = 'โหลดภาพแผนที่ไม่ได้ ลองเปิดหน้านี้ใหม่'; return } if (S.map === m) { $('load').hidden = true; redraw() } } else $('load').hidden = true
  await sync(k)
}
async function sync(k) {
  if (loaded.has(k) || !db) return
  const v = await read(k); if (v === undefined) { fails = Math.max(1, fails); status(); setTimeout(() => sync(k), 8000); return }
  loaded.add(k); fails = 0; const mine = local.get(k)
  if (good(v) && !(mine && mine.unsent && mine.at > v.at)) { local.set(k, v); queue.delete(k); if (k === key()) { S.things = why(full(v, S.map), S.map, S.plan); S.undo = []; S.redo = []; check(); ui(); redraw() } }
  else if (mine && mine.unsent && good(mine)) { const {unsent, ...rest} = mine; queue.set(k, rest); send() }
  status()
}

// ---------- an arrangement that travels in a link: all three maps, packed behind the #
const SITE = 'https://reborny777.github.io/farm-layout/'
const pipe = async (bytes, way) => new Uint8Array(await new Response(new Blob([bytes]).stream().pipeThrough(way)).arrayBuffer())
async function link() {
  const maps = {}; for (const m in F.maps) { const l = m === S.map ? S.things : (v => good(v) ? full(v, m) : start(m, S.plan))(local.get(m + '-' + S.plan)); maps[m] = l.map(t => [t.k, t.x, t.y, t.f ? 1 : 0]) }
  const name = PLANS.find(p => p.id === S.plan).name, z = await pipe(new TextEncoder().encode(JSON.stringify({v: 2, name, on: S.map, maps})), new CompressionStream('deflate-raw'))
  return (window.claude || location.protocol === 'file:' ? SITE : location.origin + location.pathname) + '#a1' + btoa(String.fromCharCode(...z)).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '')
}
async function unpack(code) {
  const raw = Uint8Array.from(atob(code.replace(/-/g, '+').replace(/_/g, '/')), c => c.charCodeAt(0)), d = JSON.parse(new TextDecoder().decode(await pipe(raw, new DecompressionStream('deflate-raw')))), maps = {}
  if (d.v !== 1 && d.v !== 2) throw new Error('version')
  for (const m in F.maps) if (Array.isArray(d.maps[m])) maps[m] = d.maps[m].filter(t => Array.isArray(t) && KINDS[t[0]] && Number.isFinite(t[1]) && Number.isFinite(t[2])).slice(0, 2000).map(t => [t[0], t[1], t[2], t[3] ? 1 : 0])
  let h = 0; for (const c of code) h = (h * 31 + c.charCodeAt(0)) | 0
  return {v: d.v, id: 'link' + (h >>> 0).toString(36), on: F.maps[d.on] ? d.on : 'town', name: 'จากลิงก์: ' + String(d.name || '').replace(/^จากลิงก์: /, '').slice(0, 40), ...maps}
}
function plans() { $('plan').replaceChildren(...PLANS.map(p => el('option', {value: p.id, textContent: p.name}))); $('plan').hidden = PLANS.length < 2; $('plan').value = S.plan }
const kept = local.get('links'); if (Array.isArray(kept)) for (const p of kept) if (p && p.id && !PLANS.some(q => q.id === p.id)) PLANS.push(p)
// a link opened here gets a place of its own in the list, so it never covers what is arranged on this computer
async function arrive() {
  const m = /^#a1([\w-]+)$/.exec(location.hash); if (!m) return null
  let p; try { p = await unpack(m[1]) } catch { ask('เปิดแบบจากลิงก์ไม่ได้', 'ลิงก์อาจขาดไปบางส่วน ลองคัดลอกใหม่ทั้งลิงก์', [['ตกลง']]); return null }
  if (!PLANS.some(q => q.id === p.id)) { PLANS.push(p); local.set('links', PLANS.filter(q => q.id.startsWith('link'))) }
  plans(); try { history.replaceState(null, '', location.pathname) } catch {}
  return {map: p.on, plan: p.id}
}
addEventListener('hashchange', async () => { const to = await arrive(); if (to) open(to.map, to.plan, true) })
async function give(title, text) {
  let u; try { u = await link() } catch { u = JSON.stringify(plain(S.map, S.plan, S.things)) }
  const copy = b => { $('askx').select(); navigator.clipboard.writeText(u).then(() => { b.textContent = 'คัดลอกแล้ว' }, () => { b.textContent = document.execCommand('copy') ? 'คัดลอกแล้ว' : 'กดค้างที่ข้อความเพื่อคัดลอก' }); return 'stay' }
  ask(title, text, [['คัดลอกลิงก์', copy], ['ปิด']], u)
}
$('share').addEventListener('click', () => give('เอาแบบนี้ไปเปิดเครื่องอื่น', 'ลิงก์นี้มีการจัดวางทั้งสามแผนที่อยู่ในตัว เปิดที่เครื่องไหนก็เห็นเหมือนกัน แก้เพิ่มแล้วต้องคัดลอกลิงก์ใหม่'))
$('done').addEventListener('click', async () => {
  const bad = problems.size ? `มี ${problems.size} ชิ้นที่ติดกรอบแดง Claude จะขยับให้พ้นน้อยที่สุด ` : '', v = plain(S.map, S.plan, S.things)
  const send = () => give('ส่งลิงก์นี้ให้ Claude ในแชต', bad + 'กดคัดลอก แล้ววางลิงก์ในแชต Claude จะอ่านตำแหน่งจากลิงก์แล้วใส่ในเกม')
  if (!db || !loaded.has(key())) { send(); return }
  $('done').disabled = true
  try { await db.doc('layouts/' + key()).set(v); queue.delete(key()); local.set(key(), v); await db.doc('ready/' + S.map).set({map: S.map, plan: S.plan, at: v.at}); fails = 0; status()
    ask('ส่งแบบให้ Claude แล้ว', bad + 'พิมพ์ในแชตว่า “จัดเสร็จแล้ว” ได้เลย ยังกลับมาแก้ได้ทุกเมื่อ', [['ตกลง']])
  } catch { send() }
  $('done').disabled = false
})

// ---------- start
const image = src => new Promise((ok, no) => { const i = new Image(); i.onload = () => ok(i); i.onerror = no; i.src = src })
new ResizeObserver(size).observe($('main')); size()
const boot = async was => {
  plans(); const last = await arrive() || (was && was.map ? was : null) || local.get('last') || {map: 'town', plan: 'now'}
  try { atlas = await image('things.webp?v=2') } catch { $('load').textContent = 'โหลดภาพของไม่ได้ ลองเปิดหน้านี้ใหม่'; return }
  const c = document.createElement('canvas'); c.width = atlas.width; c.height = atlas.height; const g = c.getContext('2d', {willReadFrequently: true}); g.drawImage(atlas, 0, 0); const d = g.getImageData(0, 0, c.width, c.height).data; shapes = new Uint8Array(c.width * c.height); for (let i = 0; i < shapes.length; i++) shapes[i] = d[i * 4 + 3]
  glows(); tray(); const opened = open(F.maps[last.map] ? last.map : 'town', last.plan, true)
  try { db = window.claude && window.claude.use ? await window.claude.use('db') : null } catch { db = null }
  dbState = db ? 'on' : 'off'; status(); await opened; if (db) { await sync(key()); send() }
}
window.claude?.hot?.snapshot?.(() => ({map: S.map, plan: S.plan}))
window.claude?.hot?.ready ? window.claude.hot.ready(boot) : boot(window.claude?.hot?.data || {})
window.EDITOR = {S, F, open, check, wrong, reach, choose, newWays, find, held, world, problems: () => problems, shut: () => shut, count, redraw, ui, start, KINDS, link}
}
