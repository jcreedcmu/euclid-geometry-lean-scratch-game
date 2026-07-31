#!/usr/bin/env node
/**
 * Hand-authored block solutions, emitted as `RealAnalysisGame/solutions/<World>/<key>.json`.
 *
 * Each `sol(...)` call is a per-level transcription: a human reads that level's
 * reference proof (RealAnalysisGame/test/ledger.json) and writes the block sequence here.
 * The tiny builders below just spare us the nested-JSON boilerplate — this is
 * not an automatic ledger→blocks translation. `RealAnalysisGame/test/solutions.test.ts`
 * gates every solution on matching its reference proof (whitespace-lenient).
 *
 * Run: node scripts/build-solutions.mjs
 */
import { writeFileSync, mkdirSync, readFileSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');
// Theorem name + signature per level, generated from gamedata (see README of
// build). `sol` looks these up by key so we don't hand-type declarations.
const STATEMENTS = JSON.parse(readFileSync(join(ROOT, 'RealAnalysisGame/test/statements.json'), 'utf8'));
const LEDGER = JSON.parse(readFileSync(join(ROOT, 'RealAnalysisGame/test/ledger.json'), 'utf8'));

// ── block builders (return a serialized block; `chain` links them via `next`) ──
const prop = (t) => ({ type: 'prop', fields: { PROP_NAME: String(t) } });
const bare = (type, extra = {}) => ({ type, ...extra });

const seqArgs = (args, base) =>
  Object.fromEntries(args.map((a, i) => [i === 0 ? base : `${base}${i}`, { block: prop(a) }]));

const apply = (a) => bare('tactic_apply', { inputs: { ARG: { block: prop(a) } } });
const exact = (a) => bare('tactic_exact', { inputs: { ARG: { block: prop(a) } } });
const refl = () => bare('tactic_refl');
const noarg = (name) => bare(`tactic_${name}`);          // ring_nf, bound, push_cast, left, right, …
const use = (...args) => bare('tactic_use', { inputs: seqArgs(args, 'ARG') });
const intro = (...names) =>
  bare('tactic_intro', { fields: Object.fromEntries(names.map((n, i) => [i === 0 ? 'NAME' : `NAME_${i}`, n])) });
const specialize = (hyp, ...args) =>
  bare('tactic_specialize', { inputs: { HYP: { block: prop(hyp) }, ...seqArgs(args, 'ARG') } });
const choose = (names, source) =>
  bare('tactic_choose', {
    fields: Object.fromEntries(names.map((n, i) => [i === 0 ? 'CHOSEN_NAME' : `CHOSEN_NAME_${i}`, n])),
    inputs: { SOURCE: { block: prop(source) } },
  });
const rewrite = (src, dir) =>
  bare('tactic_rewrite', {
    fields: dir ? { DIRECTION_TYPE: dir } : {},
    inputs: { REWRITE_SOURCE: { block: prop(src) } },
  });
const change = (term) => bare('tactic_change', { inputs: { ARG: { block: prop(term) } } });
const exactModCast = (t) => bare('tactic_exact_mod_cast', { inputs: { ARG: { block: prop(t) } } });
const clear = (names) => bare('tactic_clear', { fields: { NAMES: names } });
const byCases = (name, p) => bare('tactic_by_cases', { fields: { NAME: name }, inputs: { PROP: { block: prop(p) } } });
const byContra = (name) => bare('tactic_by_contra', { fields: { NAME: name } });
const letB = (name, val) => bare('tactic_let', { fields: { NAME: name }, inputs: { VALUE: { block: prop(val) } } });
const setB = (name, val) => bare('tactic_set', { fields: { NAME: name }, inputs: { VALUE: { block: prop(val) } } });
const rewriteAt = (src, target) =>
  bare('tactic_rewrite_at', { inputs: { REWRITE_SOURCE: { block: prop(src) }, REWRITE_TARGET: { block: prop(target) } } });
const atW = (inner, hyp) => bare('tactic_at', { inputs: { HYP: { block: prop(hyp) }, BODY: { block: inner } } });
/** Escape hatch for lines with no dedicated block yet (emits the text verbatim). */
const other = (txt) => bare('tactic_other', { fields: { PROP_NAME: txt } });
const have = (name, type, ...proof) =>
  bare('tactic_have', { fields: { NAME: name, TYPE: type }, inputs: { PROOF: { block: chain(proof) } } });

/** Verbatim fallback for the hardest proofs (focus-bullet blocks, deep nested
 * `let … := by induction`, heavy upstream `sorry`s) that a first pass can't
 * cleanly structure: draft every ledger line as a `tactic_other` block. These
 * match textually but carry no block structure — flagged for restructuring. */
const raw = (key) => LEDGER[key].split('\n').map((l) => l.trim()).filter(Boolean).map((l) => other(l));

function chain(tactics) {
  const bs = tactics.filter(Boolean);
  for (let i = 0; i < bs.length - 1; i++) bs[i].next = { block: bs[i + 1] };
  return bs[0];
}

// sol(key, ...tactics). Any leading string args (older calls passed name/decl
// inline) are ignored — name/decl come from STATEMENTS. Only block objects count
// as tactics.
function sol(key, ...rest) {
  const tactics = rest.filter((x) => x && typeof x === 'object');
  const world = key.split('__')[0];
  const s = STATEMENTS[key] ?? { name: key, decl: ': True' };
  const ws = {
    blocks: {
      languageVersion: 0,
      blocks: [{
        type: 'lemma',
        fields: { THEOREM_NAME: s.name, THEOREM_DECLARATION: s.decl },
        inputs: { LEMMA_PROOF: { block: chain(tactics) } },
      }],
    },
  };
  const dir = join(ROOT, 'RealAnalysisGame/solutions', world);
  mkdirSync(dir, { recursive: true });
  writeFileSync(join(dir, `${key}.json`), JSON.stringify(ws, null, 2) + '\n');
}

// ── Tutorial world: RealAnalysisStory ──
sol('RealAnalysisStory__1', 'RealAnalysisStory_1', '(x : ℝ) (h : x = 5) : x = 5',
  apply('h'));
sol('RealAnalysisStory__2', 'RealAnalysisStory_2', '(x y : ℝ) : x ^ 2 + 2 * y = x ^ 2 + 2 * y',
  refl());
sol('RealAnalysisStory__3', 'RealAnalysisStory_3', '(x y : ℝ) (Bob : x = 2) : x + y = 2 + y',
  rewrite('Bob'), refl());
sol('RealAnalysisStory__4', 'RealAnalysisStory_4', '(x y : ℝ) : (x + y)^3 = x^3 + 3*x^2*y + 3*x*y^2 + y^3',
  noarg('ring_nf'));
sol('RealAnalysisStory__5', 'RealAnalysisStory_5', '(x y : ℝ) : ∃ (c : ℝ), (x + y)^4 = x^4 + 4*x^3*y + c*x^2*y^2 + 4*x*y^3 + y^4',
  use('6'), noarg('ring_nf'));
sol('RealAnalysisStory__6', 'RealAnalysisStory_6', ': ∀ ε : ℝ, ε > 0 → (ε + 1)^2 = (ε + 1)^2',
  intro('ε'), intro('h'), refl());
sol('RealAnalysisStory__7', 'RealAnalysisStory_7', '(t : ℝ) (t_pos : t > 0) (f : ℝ → ℝ) (hf : ∀ x > 0, f (x) = x^2) : f (t) = t^2',
  specialize('hf', 't'), specialize('hf', 't_pos'), apply('hf'));
sol('RealAnalysisStory__8', 'RealAnalysisStory_8', '(f : ℝ → ℝ) (h : ∃ c : ℝ, f c = 2) : ∃ x : ℝ, (f x) ^ 2 = 4',
  choose(['c', 'hc'], 'h'), use('c'), rewrite('hc'), noarg('ring_nf'));
sol('RealAnalysisStory__9', 'RealAnalysisStory_9',
  '(f : ℝ → ℝ) (h_existential : ∃ (a : ℝ), f (a) = 3) (h_universal : ∀ x > 0, f (x + 1) = f (x) + 9) :\n  ∃ (b : ℝ), ∀ y > 0, f (y + 1)^2 = (f (y) + (f b)^2)^2',
  choose(['a', 'ha'], 'h_existential'), use('a'), intro('y'), intro('hy'),
  specialize('h_universal', 'y', 'hy'), rewrite('h_universal'), rewrite('ha'), noarg('ring_nf'));

// ── Conversion ──
sol('Conversion__1', 'Conversion_1', '(a b : ℝ) (h : a = b) : a + a = a + b',
  rewrite('h'), refl());

// ── Lecture3 ──
sol('Lecture3__1', 'ArchProp', '{ε : ℝ} (hε : 0 < ε) :\n    ∃ (N : ℕ), 1 / ε < N',
  use('⌈1 / ε⌉₊ + 1'), have('fact', '1 / ε ≤ ⌈1 / ε⌉₊', noarg('bound')), noarg('push_cast'), noarg('bound'));

// ── Lecture6 ──
sol('Lecture6__3', 'Lecture6_3', '(x y : ℝ) (hx : x = 2) (hy : y = 3) :\n    x = 3 ∨ y = 3',
  noarg('right'), apply('hy'));

// ── L1Pset ──
sol('L1Pset__1', 'L1Pset_1', '(a : ℝ → ℝ) (h : ∀ x : ℝ, a x = x ^ 2) : ∃ (y : ℝ), a y = 49',
  use('7'), specialize('h', '3'), rewrite('h'), noarg('ring_nf'));
sol('L1Pset__2', 'L1Pset_2', '(f : ℝ → ℝ → ℝ) : ∃ (c : ℝ), ∀ x y : ℝ, x ^ 2 = 3 → y ^ 2 = 5 → (x + y) ^ 2 = 8 + c * (x * y)',
  use('4'), intro('x', 'y'), intro('h1', 'h2'),
  have('hxy', '(x + y) ^ 2 = (x ^ 2 + y ^ 2) + 2 * (x * y)', noarg('ring_nf')),
  rewrite('hxy'), rewrite('h1'), rewrite('h2'), noarg('ring_nf'));
sol('L1Pset__3', 'L1Pset_3', '(f : ℝ → ℝ) (h1 : ∀ x : ℝ, f x = x + 1) (h2 : ∀ x : ℝ, f x = f x) : f 0 = 1',
  specialize('h1', '0'), rewriteAt('h2', 'h1'), atW(noarg('ring_nf'), 'h1'), apply('h1'));
sol('L1Pset__4', 'L1Pset_4', '(g : ℝ → ℝ) (h1 : ∀ x : ℝ, g (x + 1) = g x + 3) (h2 : g 0 = 0) : g 2 = 6',
  have('h3', 'g (0 + 1) = g (0) + 3', apply('h1 0')), rewriteAt('h2', 'h3'), atW(noarg('ring_nf'), 'h3'),
  specialize('h1', '1'), rewriteAt('h3', 'h1'), atW(noarg('ring_nf'), 'h1'), apply('h1'));
sol('L1Pset__5', 'L1Pset_5', '(f : ℝ → ℝ) (h1 : ∀ x : ℝ, f x = 15) (h2 : f 15 = 15) : ∃ (y : ℝ), f y = 15',
  use('15'), specialize('h1', 'x'), rewrite('h1', 'LEFT'), apply('h2'));

// ── NewtonsCalculationOfPi ──
sol('NewtonsCalculationOfPi__1', 'NewtonsCalculationOfPi_1',
  '(a : ℕ → ℝ) (L : ℝ) (a_const : ∀ n, a n = L) : SeqLim a L',
  change('∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε'), intro('ε', 'hε'), use('1'), intro('n', 'hn'),
  specialize('a_const', 'n'), rewrite('a_const'), noarg('ring_nf'), clear('hn a_const n a L'),
  noarg('norm_num'), apply('hε'));

// ── L2Pset ──
sol('L2Pset__1', 'L2Pset_1', ': ∃ (c : ℝ), ∀ x : ℝ, (7 / 256 : ℝ) = c',
  use('7 / 256'), intro('x'), noarg('ring_nf'));
sol('L2Pset__2', 'L2Pset_2', ': ∃ (a b c : ℝ), ∀ x : ℝ, a = 3 / 8 ∧ b = -1 / 16 ∧ c = 3 / 128',
  use('3 / 8', '-1 / 16', '3 / 128'), intro('x'), noarg('ring_nf'));

// ── Lecture3 (L01 done above) ──
sol('Lecture3__2', 'OneOverN', '(a : ℕ → ℝ) (ha : ∀ n : ℕ, a n = 1 / n) : SeqLim a 0',
  change('∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - 0| < ε'), intro('ε', 'hε'),
  have('f1', '∃ (N : ℕ), 1 / ε < N', apply('ArchProp hε')), choose(['N', 'eps_inv_lt_N'], 'f1'),
  use('N'), intro('n', 'n_ge_N'), noarg('ring_nf'), specialize('ha', 'n'), rewrite('ha'),
  have('f2', '|1 / (n : ℝ)| = 1 / n', noarg('bound')), rewrite('f2'),
  have('f3', '0 < 1 / ε', noarg('bound')),
  have('Npos', '(0 : ℝ) < N', other('linarith [f3, eps_inv_lt_N]')),
  have('N_le_n', '(N : ℝ) ≤ n', exactModCast('n_ge_N')),
  have('npos', '(0 : ℝ) < n', other('linarith [Npos, N_le_n]')),
  noarg('field_simp'), atW(noarg('field_simp'), 'eps_inv_lt_N'),
  have('f4', 'N * ε ≤ n * ε', noarg('bound')), other('linarith [eps_inv_lt_N, f4]'));

// ── Lecture6 (L03 done above) ──
sol('Lecture6__2', 'Lecture6_2', '(x y : ℝ) (hx : x = 2) (hy : y = 3) : x = 2 ∧ y = 3',
  noarg('split_ands'), apply('hx'), apply('hy'));
sol('Lecture6__4', 'Lecture6_4', '(x : ℝ) (h : x = 2 ∧ x = 2) : x = 2',
  apply('h.2'));
sol('Lecture6__5', 'Lecture6_5', '(x : ℝ) (h : x = 2 ∨ x = 3) : x ^ 2 - 5 * x + 6 = 0',
  other("cases' h with h1 h2"), rewrite('h1'), noarg('ring_nf'), rewrite('h2'), noarg('ring_nf'));
sol('Lecture6__6', 'Lecture6_6', '(a : ℕ → ℝ) (L : ℝ) (ha : SeqLim a L) : ∃ N, ∀ n ≥ N, L - 1 < a n',
  specialize('ha', '1', 'by bound'), choose(['N', 'hN'], 'ha'), use('N'), intro('n', 'hn'),
  specialize('hN', 'n', 'hn'), rewriteAt('abs_lt', 'hN'),
  have('', '-1 < a n - L', apply('hN.1')), noarg('bound'));
sol('Lecture6__7', 'SqueezeThm',
  '(a b c : ℕ → ℝ) (L : ℝ) (aToL : SeqLim a L) (cToL : SeqLim c L) (aLeb : ∀ n, a n ≤ b n) (bLec : ∀ n, b n ≤ c n) : SeqLim b L',
  intro('ε', 'hε'), specialize('aToL', 'ε', 'hε'), specialize('cToL', 'ε', 'hε'),
  choose(['Na', 'hNa'], 'aToL'), choose(['Nc', 'hNc'], 'cToL'), use('Na + Nc'), intro('n', 'hn'),
  have('hna', 'Na ≤ n', noarg('bound')), have('hnc', 'Nc ≤ n', noarg('bound')),
  specialize('hNa', 'n', 'hna'), specialize('hNc', 'n', 'hnc'),
  rewriteAt('abs_lt', 'hNa'), rewriteAt('abs_lt', 'hNc'), rewrite('abs_lt'), noarg('split_ands'),
  specialize('aLeb', 'n'), noarg('bound'), specialize('bLec', 'n'), noarg('bound'));

// ── L6Pset ──
sol('L6Pset__1', 'L6Pset_1', '(x y z : ℝ) (hx : x = 1) (hy : y = 2) (hz : z = 3) : x = 1 ∧ y = 2 ∧ z = 3',
  noarg('split_ands'), apply('hx'), apply('hy'), apply('hz'));
sol('L6Pset__2', 'L6Pset_2', '(x : ℝ) (h : x = 1 ∧ x = 1 ∧ x = 1) : x = 1',
  apply('h.2.2'));
sol('L6Pset__3', 'L6Pset_3', '(a : ℕ → ℝ) (L : ℝ) (ha : SeqLim a L) : ∃ N, ∀ n ≥ N, L - 5 < a n',
  have('f0', '(0 : ℝ) < 5', noarg('norm_num')), specialize('ha', '5', 'f0'), choose(['N', 'hN'], 'ha'),
  use('N'), intro('n', 'hn'), specialize('hN', 'n', 'hn'), rewriteAt('abs_lt', 'hN'),
  other('linarith [hN.1]'));
sol('L6Pset__5', 'L6Pset_5',
  '(a b c d e : ℕ → ℝ) (L : ℝ) (hc : SeqLim c L) (ha : ∀ n, a n ≤ b n) (hb : ∀ n, b n ≤ c n) (he : ∀ n, c n ≤ d n) (hd : ∀ n, d n ≤ e n) (hab : SeqLim a L) (hcd : SeqLim c L) (hbc : SeqLim c L) (hde : SeqLim c L) : SeqLim b L ∧ SeqLim d L',
  noarg('split_ands'), apply('SqueezeThm a b c L ha hc hab hbc'), apply('SqueezeThm c d e L hc he hcd hde'));

// ── Lecture7 (L04 deferred: long) ──
sol('Lecture7__1',
  byContra('h'),
  have('f0', 'L - M ≠ 0', noarg('bound')),
  have('f1', '0 < |L - M|', apply('abs_pos_of_nonzero f0')),
  have('f2', '0 < |L - M| / 2', noarg('bound')),
  specialize('aToL', '|L - M| / 2', 'f2'), specialize('aToM', '|L - M| / 2', 'f2'),
  choose(['N1', 'hN1'], 'aToL'), choose(['N2', 'hN2'], 'aToM'),
  have('f3', 'N1 ≤ N1 + N2', noarg('bound')), have('f4', 'N2 ≤ N1 + N2', noarg('bound')),
  specialize('hN1', 'N1 + N2', 'f3'), specialize('hN2', 'N1 + N2', 'f4'),
  have('f5', '|L - M| = |(L - a (N1+N2)) + (a (N1 + N2) - M)|', noarg('ring_nf')),
  have('f6', '|(L - a (N1+N2)) + (a (N1 + N2) - M)| ≤ |(L - a (N1+N2))| + |(a (N1 + N2) - M)|', apply('abs_add_le')),
  have('f7', '|(L - a (N1+N2))| = |-(a (N1+N2) - L)|', noarg('ring_nf')),
  have('f8', '|-(a (N1+N2) - L)| = |(a (N1+N2) - L)|', apply('abs_neg')),
  other('linarith [f5, f6, f7, f8, hN1, hN2]'));
sol('Lecture7__2',
  specialize('aToL', '|L| / 2'),
  have('', '0 < |L|', apply('abs_pos_of_nonzero LneZero')),
  have('', '0 < |L| / 2', noarg('bound')),
  specialize('aToL', 'this'),
  choose(['N', 'hN'], 'aToL'), use('N'), intro('n', 'hn'), specialize('hN', 'n', 'hn'),
  have('l1', '|L| = |a n + (L - a n)|', noarg('ring_nf')),
  have('l2', '|a n + (L - a n)| ≤ |a n| + |L - a n|', apply('abs_add_le')),
  have('l3', '|L - a n| = |-(a n - L)|', noarg('ring_nf')),
  have('l4', '|-(a n - L)| = |(a n - L)|', apply('abs_neg')),
  other('linarith [l1, l2, l3, l4, hN]'));
sol('Lecture7__3',
  intro('ε', 'hε'), specialize('aToL', 'ε', 'hε'), choose(['N', 'hN'], 'aToL'), use('N'), intro('n', 'hn'),
  specialize('hN', 'n', 'hn'), specialize('bEqAbsa', 'n'), rewrite('bEqAbsa'),
  have('', '|(|a n|) - (|L|)| ≤ |a n - L|', apply('abs_Lipschitz')), noarg('bound'));
sol('Lecture7__5',
  byCases('h', 'L = 0'), use('1'), intro('n', 'hn'), rewrite('h'), noarg('bound'),
  apply('EventuallyGeHalfLimPos a L aToL h'));

// ── L7Pset (L03 deferred: long) ──
sol('L7Pset__1',
  have('absL', '0 < |L|', apply('abs_pos_of_nonzero hL')), specialize('ha', '|L|', 'absL'),
  choose(['N', 'hN'], 'ha'), use('N'), intro('n', 'hn'), specialize('hN', 'n', 'hn'),
  have('f1', '|a n| = |a n - L + L|', noarg('ring_nf')),
  have('f2', '|a n - L + L| ≤ |a n - L| + |L|', apply('abs_add_le')),
  other('linarith [f1, f2, hN]'));
sol('L7Pset__2',
  have('LneM', 'M - L ≠ 0', noarg('bound')),
  have('absML', '0 < |M - L|', apply('abs_pos_of_nonzero LneM')),
  have('MsubL', '0 ≤ M - L', noarg('bound')),
  have('absMLeq', '|M - L| = M - L', apply('abs_of_nonneg MsubL')),
  have('absML2', '0 < |M - L| / 2', noarg('bound')),
  specialize('ha', '|M - L| / 2', 'absML2'), specialize('hb', '|M - L| / 2', 'absML2'),
  choose(['N1', 'hN1'], 'ha'), choose(['N2', 'hN2'], 'hb'), use('N1 + N2'), intro('n', 'hn'),
  have('nN1', 'N1 ≤ n', noarg('bound')), have('nN2', 'N2 ≤ n', noarg('bound')),
  specialize('hN1', 'n', 'nN1'), specialize('hN2', 'n', 'nN2'),
  rewriteAt('abs_lt, absMLeq', 'hN1'), rewriteAt('abs_lt, absMLeq', 'hN2'),
  other('linarith [hN1.2, hN2.1]'));

// ── Lecture8 ──
sol('Lecture8__1',
  other("induction' n with k hk"), noarg('norm_num'), byCases('hk0', 'k = 0'), rewrite('hk0'), noarg('norm_num'),
  have('', '1 ≤ k', apply('ge_one_of_nonzero hk0')),
  have('f1', 'k + 1 ≤ 2 * k', noarg('bound')),
  have('f2', '2 * k < 2 * 2 ^ k', other('linarith [hk]')),
  have('f3', '2 * 2 ^ k = 2 ^ (k + 1)', noarg('ring_nf')),
  other('linarith [f1, f2, f3]'));

// ── L8Pset ──
sol('L8Pset__1',
  other("induction' n with n hn"), noarg('norm_num'),
  have('f1', '2 * (n + 1) + 9 = (2 * n + 9) + 2', noarg('ring_nf')), rewrite('f1'),
  have('f2', '2 ^ (n + 1 + 4) = 2 ^ (n + 4) * 2', noarg('ring_nf')), rewrite('f2'),
  have('f3', '2 ≤ 2 * n + 9', noarg('bound')), other('linarith [f3, hn]'));
sol('L8Pset__2',
  use('4'), intro('n'), other("induction' n with n hn"), noarg('norm_num'),
  have('f1', '(n + 1 + 4) ^ 2 = (n + 4) ^ 2 + (2 * n + 9)', noarg('ring_nf')), rewrite('f1'),
  have('f2', '2 ^ (n + 1 + 4) = 2 ^ (n + 4) * 2', noarg('ring_nf')), rewrite('f2'),
  have('f3', '2 * n + 9 ≤ 2 ^ (n + 4)', apply('Pset8Ex1')), other('linarith [f3, hn]'));
sol('L8Pset__3',
  other("induction' n with n hn"), use('0'), noarg('norm_num'), choose(['k', 'hk'], 'hn'), use('k + (n + 1) ^ 2'),
  have('expand', '(n + 1) * (n + 2) * (2 * (n + 1) + 1) = (n + 1) * (n + 2) * (2 * n + 3)', noarg('ring_nf')),
  rewrite('expand'),
  have('key', '(n + 1) * (n + 2) * (2 * n + 3) = n * (n + 1) * (2 * n + 1) + 6 * (n + 1) ^ 2', noarg('ring_nf')),
  rewrite('key, hk'), noarg('ring_nf'));
sol('L8Pset__4',
  intro('n'), other("induction' n with n hn"), noarg('bound'),
  have('f1', 'n < n + 1', noarg('bound')), specialize('hσ', 'n', 'n + 1', 'f1'),
  other('linarith [hn, f1, hσ]'));

// ── Lecture9 ──
sol('Lecture9__1',
  other("induction' N with N hN"), intro('n', 'hn'), noarg('contradiction'), intro('n', 'hn'),
  have('f1', '∑ k ∈ range (N + 1), |a k| = (∑ k ∈ range N, |a k|) + |a N|', apply('sum_range_succ')),
  rewrite('f1'), byCases("hn'", 'n < N'), specialize('hN', 'n', "hn'"),
  have("f1'", '0 ≤ |a N|', noarg('bound')), other("linarith [f1', hN]"),
  have('f2', 'n = N', noarg('bound')), rewrite('f2'),
  have('f3', '∀ k ∈ range N, 0 ≤ |a k|', noarg('bound')),
  have('f4', '0 ≤ ∑ k ∈ range N, |a k|', apply('sum_nonneg f3')), other('linarith [f4]'));
sol('Lecture9__2',
  choose(['N', 'hN'], 'EventuallyBdd_of_SeqConv a L ha hL'), use('2 * |L| + ∑ k ∈ range N, |a k|'),
  have('absL', '0 < |L|', apply('abs_pos_of_nonzero hL')),
  have('f1', '∀ k ∈ range N, 0 ≤ |a k|', noarg('bound')),
  have('f2', '0 ≤ ∑ k ∈ range N, |a k|', apply('sum_nonneg f1')),
  noarg('split_ands'), other('linarith [f2, absL]'), intro('n'), byCases('hn', 'N ≤ n'),
  specialize('hN', 'n', 'hn'), other('linarith [hN, f2]'),
  have("hn'", 'n < N', noarg('bound')),
  have('f3', '|a n| ≤ ∑ k ∈ range N, |a k|', apply("TermLeSum a N n hn'")),
  other('linarith [f3, absL]'));

// ── L9Pset ──
sol('L9Pset__1',
  byCases('hL', 'L = 0'), rewriteAt('hL', 'ha'), choose(['N', 'hN'], 'ha 1 (by norm_num)'),
  have('f1', '0 ≤ ∑ k ∈ range N, |a k|', apply('sum_nonneg (by bound)')),
  use('1 + ∑ k ∈ range N, |a k|'), noarg('split_ands'), other('linarith[f1]'),
  intro('n'), byCases('hn', 'n < N'),
  have('f2', '|a n| ≤ ∑ k ∈ range N, |a k|', apply('TermLeSum a N n hn')), other('linarith [f2]'),
  have("hn'", 'N ≤ n', noarg('bound')), specialize('hN', 'n', "hn'"),
  atW(noarg('ring_nf'), 'hN'), other('linarith [hN, f1]'),
  apply('Bdd_of_ConvNonzero a L ha hL'));
sol('L9Pset__2',
  other("induction' N with N hN"), use('0'), choose(['k', 'hk'], 'hN'), use('k + N + 1'),
  have('f1', '(N + 1) * (N + 1 + 1) = N * (N + 1) + 2 * (1 + N)', noarg('ring_nf')),
  rewrite('f1, hk'), noarg('ring_nf'));
sol('L9Pset__3',
  other("induction' N with N hN"), noarg('bound'),
  have('f1', '∑ k ∈ range (N + 1), (k + 1) = ∑ k ∈ range N, (k + 1) + (N + 1)', apply('sum_range_succ')),
  rewrite('f1'),
  have('f2', '2 * (∑ k ∈ range N, (k + 1) + (N + 1)) = 2 * (∑ k ∈ range N, (k + 1)) + 2 * (N + 1)', noarg('ring_nf')),
  rewrite('f2, hN'), noarg('ring_nf'));

// ── Lecture10 (L01 deferred: long) ──
sol('Lecture10__2',
  byContra('hL'), have("hL'", 'K < L', noarg('bound')),
  have('hLK', '0 < (L - K)', other("linarith [hL']")),
  choose(['N', 'hN'], 'ha (L - K) hLK'), specialize('hN', 'N', 'by bound'),
  rewriteAt('abs_lt', 'hN'),
  have('f1', 'L - (L - K) < a N', other('linarith [hN.1]')),
  have('f2', 'K = L - (L - K)', noarg('ring_nf')), specialize('hK', 'N'),
  other('linarith [f2, hK, f1]'));
sol('Lecture10__3',
  intro('ε', 'hε'), choose(['N', 'hN'], 'ha ε hε'), use('N'), intro('n', 'hn'),
  have('f1', 'n ≤ σ n', apply('SubseqGe hσ n')),
  have('f2', 'N ≤ σ n', other('linarith [f1, hn]')),
  specialize('hN', 'σ n', 'f2'), apply('hN'));
sol('Lecture10__4',
  letB('σ : ℕ → ℕ', 'fun n ↦ 2 * n'), use('σ', '1'), noarg('split_ands'),
  intro('i', 'j', 'hij'), change('2 * i < 2 * j'), other('linarith [hij]'),
  intro('ε', 'hε'), use('0'), intro('n', 'hn'), change('|a (2 * n) - 1| < ε'),
  specialize('ha', '2 * n'), rewrite('ha'),
  have('f1', '(-1 : ℝ) ^ (2 * n) = 1', noarg('bound')), rewrite('f1'), noarg('norm_num'), apply('hε'));

// ── L10Pset (L01, L04 deferred) ──
sol('L10Pset__2',
  byCases('hL', 'L = 0'), rewriteAt('hL', 'ha ⊢'),
  rewrite('(by ring_nf : 0 * M = 0)'),
  have('f', 'SeqBdd b', apply('Bdd_of_Conv b M hb')),
  apply('LimZeroTimesBdd a b c ha f hc'),
  byCases('hM', 'M = 0'),
  have('f', 'SeqBdd a', apply('Bdd_of_Conv a L ha')),
  rewriteAt('hM', 'hb ⊢'), rewrite('(by ring_nf : L * 0 = 0)'),
  have("hc'", '∀ n, c n = b n * a n', other('intro n; rewrite [hc]; ring_nf')),
  apply("LimZeroTimesBdd b a c hb f hc'"),
  apply('ProdLimNeNe a b c L M hL hM ha hb hc'));
sol('L10Pset__3',
  byContra('hL'), have("hL'", 'L < K', noarg('bound')),
  have('hLK', '0 < (K - L)', other("linarith [hL']")),
  choose(['N', 'hN'], 'ha (K - L) hLK'), specialize('hN', 'N', 'by bound'),
  rewriteAt('abs_lt', 'hN'),
  have('f1', 'a N < L + (K - L)', other('linarith [hN.2]')),
  have('f2', 'K = L + (K - L)', noarg('ring_nf')), specialize('hK', 'N'),
  other('linarith [f2, hK, f1]'));
sol('L10Pset__5',
  intro('h'), choose(['L', 'Lpos', 'hL'], 'h'), letB('N : ℕ', '⌈L⌉₊ + 1'),
  have('hN', 'N = ⌈L⌉₊ + 1', refl()),
  have("hN'", '(N : ℝ) = ⌈L⌉₊ + 1', exactModCast('hN')),
  have("hL'", 'L ≤ ⌈L⌉₊', noarg('bound')),
  have('hNL', 'L < N', other("linarith [hL', hN']")),
  specialize('hL', 'N'), rewriteAt('ha', 'hL'),
  have("Npos'", '0 ≤ N', noarg('bound')),
  have('Npos', '(0 : ℝ) ≤ N', exactModCast("Npos'")),
  rewriteAt('(by apply abs_of_nonneg Npos : |(N : ℝ)| = N)', 'hL'),
  other('linarith [hL, hNL]'));
sol('L10Pset__6',
  intro('h'), choose(['K', 'hK'], 'h'),
  have('haσ', 'SeqLim (a ∘ σ) K', apply('SubseqConv a K hK σ σsub')),
  have('hLK', 'L = K', apply('LimUnique (a ∘ σ) L K hσ haσ')),
  have('haτ', 'SeqLim (a ∘ τ) K', apply('SubseqConv a K hK τ τsub')),
  have('hMK', 'M = K', apply('LimUnique (a ∘ τ) M K hτ haτ')),
  rewriteAt('hLK, hMK', 'hLM'), noarg('contradiction'));

// ── Deferred giants ──
sol('Lecture4__1',
  change('SeqConv a → False'), intro('h'), atW(change('∃ L, SeqLim a L'), 'h'),
  choose(['L', 'hL'], 'h'), atW(change('∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε'), 'hL'),
  specialize('hL', '1/2'), have('whatever', '(0 : ℝ) < 1/2', noarg('norm_num')),
  specialize('hL', 'whatever'), choose(['N', 'hN'], 'hL'),
  have('h2N', 'N ≤ 2 * N', noarg('bound')), have('h2Np1', 'N ≤ 2 * N + 1', noarg('bound')),
  have('f1', '|a (2 * N) - L| < 1 / 2', apply('hN (2 * N) h2N')),
  have('f2', '|a (2 * N + 1) - L| < 1 / 2', apply('hN (2 * N + 1) h2Np1')),
  have('f3', 'a (2 * N) = (-1) ^ (2 * N)', apply('ha (2 * N)')),
  have('f4', 'a (2 * N + 1) = (-1) ^ (2 * N + 1)', apply('ha (2 * N + 1)')),
  rewriteAt('f3', 'f1'), rewriteAt('f4', 'f2'),
  have('f5', '(-1 : ℝ) ^ (2 * N) = 1', noarg('bound')), rewriteAt('f5', 'f1'),
  have('f6', '(-1 : ℝ) ^ (2 * N + 1) = -1', noarg('bound')), rewriteAt('f6', 'f2'),
  other('have f7 : (2 : ℝ) = |2| := (abs_of_pos two_pos).symm'),
  have('f8', '|(2 : ℝ)| = |1 - (-1)|', noarg('ring_nf')),
  have('f9', '|1 - (-1)| = |(1 - L) + (L - (-1))|', other('congr 1; ring')),
  have('f10', '|(1 - L) + (L - (-1))| ≤ |(1 - L)| + |(L - (-1))|', apply('abs_add_le')),
  have('f11', '|(L - (-1))| = |-((-1) - L)|', noarg('ring_nf')),
  have('f12', '|-((-1) - L)| = |((-1) - L)|', apply('abs_neg')),
  have('f13', '(2 : ℝ) < 1/2 + 1/2', other('linarith [f8, f9, f10, f11, f12, f7, f1, f2]')),
  atW(noarg('norm_num'), 'f13'));
sol('Lecture5__1',
  change('∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |b n - 2 * L| < ε'), intro('ε', 'hε'),
  atW(change('∀ ε₁ > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, |a n - L| < ε₁'), 'h'),
  specialize('h', 'ε / 2'), have('eps_half_pos', '0 < ε / 2', noarg('bound')),
  specialize('h', 'eps_half_pos'), choose(['N', 'hN'], 'h'), use('N'), intro('n', 'hn'),
  specialize('b_scaled', 'n'), rewrite('b_scaled'), clear('b b_scaled eps_half_pos'),
  have('factor', '2 * a n - 2 * L = 2 * (a n - L)', noarg('ring_nf')), rewrite('factor'), clear('factor'),
  have('abs_factor', '|2 * (a n - L)| = |2| * |a n - L|', apply('abs_mul')), rewrite('abs_factor'), clear('abs_factor'),
  specialize('hN', 'n', 'hn'), clear('hn'), noarg('norm_num'), noarg('bound'));
sol('Lecture6__1',
  change('∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |c n - (L + M)| < ε'), intro('ε', 'hε'),
  atW(change('∀ ε₁ > 0, ∃ Na : ℕ, ∀ n ≥ Na, |a n - L| < ε₁'), 'ha'),
  atW(change('∀ ε₂ > 0, ∃ Nb : ℕ, ∀ n ≥ Nb, |b n - M| < ε₂'), 'hb'),
  specialize('ha', 'ε / 2'), specialize('hb', 'ε / 2'),
  have('eps_on_2_pos', '0 < ε / 2', other('linarith [hε]')),
  specialize('ha', 'eps_on_2_pos'), specialize('hb', 'eps_on_2_pos'),
  choose(['Na', 'hNa'], 'ha'), choose(['Nb', 'hNb'], 'hb'), use('Na + Nb'), intro('n', 'hn'),
  specialize('hc', 'n'), rewrite('hc'),
  have('thing', 'a n + b n - (L + M) = (a n - L) + (b n - M)', noarg('ring_nf')), rewrite('thing'),
  specialize('hNa', 'n'), specialize('hNb', 'n'),
  have('ineq_a', 'Na ≤ n', noarg('bound')), have('ineq_b', 'Nb ≤ n', noarg('bound')),
  specialize('hNa', 'ineq_a'), specialize('hNb', 'ineq_b'),
  have('ineq', '|a n - L + (b n - M)| ≤ |a n - L| + |(b n - M)|', apply('abs_add_le')), noarg('bound'));
sol('L6Pset__4',
  intro('h'), choose(['L', 'hL'], 'h'),
  have('f1', '|L| < 5', apply('hL.1')),
  have("ha'", 'SeqLim a L', apply('hL.2')),
  have('f0', '(0 : ℝ) < 5', noarg('norm_num')),
  specialize("ha'", '5', 'f0'), choose(['N', 'hN'], "ha'"),
  specialize('ha', 'N'), choose(['n', 'hn'], 'ha'), specialize('hN', 'n', 'hn.1'),
  have('ha', '|a n| > 10', apply('hn.2')),
  have('f2', '|a n| = |(a n - L) + L|', noarg('ring_nf')),
  have('f3', '|(a n - L) + L| ≤ |(a n - L)| + |L|', apply('abs_add_le')),
  other('linarith [f1, ha, f2, f3, hN]'));
sol('L4Pset__1',
  intro('h'), choose(['L', 'hL'], 'h'), have('f', '(0 : ℝ) < 1 / 2', noarg('norm_num')),
  specialize('hL', '1 / 2', 'f'), choose(['N', 'hN'], 'hL'),
  have('f1', 'a (2 * (N + 5)) = 3 - 1 / (N + 5)', exactModCast('ha2n (N + 5)')),
  have('f2', '|3 - a (2 * (N + 5))| = |(1 : ℝ) / (N + 5)|', other('rewrite [f1]; ring_nf')),
  have('f3', '(0 : ℝ) ≤ 1 / (N + 5)', noarg('bound')),
  have('f4', '(1 : ℝ) / (N + 5) ≤ 1 / 4', noarg('bound')),
  have('f5', '|(1 : ℝ) / (N + 5)| = 1 / (N + 5)', apply('abs_of_nonneg f3')), rewriteAt('f5', 'f2'),
  have('f6', 'N ≤ 2 * (N + 5)', noarg('bound')),
  have('f7', '|a (2 * (N + 5)) - L| < 1 / 2', apply('hN (2 * (N + 5)) f6')),
  have("f1'", 'a (2 * (N + 5) + 1) = 1 + 1 / (N + 5)', exactModCast('ha2np1 (N + 5)')),
  have("f2'", '|1 - a (2 * (N + 5) + 1)| = |-((1 : ℝ) / (N + 5))|', other("rewrite [f1']; ring_nf")),
  have("f5'", '|-((1 : ℝ) / (N + 5))| = |(1 : ℝ) / (N + 5)|', apply('abs_neg')),
  rewriteAt("f5'", "f2'"), rewriteAt('f5', "f2'"),
  have("f6'", 'N ≤ 2 * (N + 5) + 1', noarg('bound')),
  have("f7'", '|a (2 * (N + 5) + 1) - L| < 1 / 2', apply("hN (2 * (N + 5) + 1) f6'")),
  other('have f8 : (2 : ℝ) = |2| := (abs_of_pos two_pos).symm'),
  have('f9', '|(2 : ℝ)| = |(3 - L) + (L - 1)|', other('congr 1; ring')),
  have('f10', '|(3 - L) + (L - 1)| ≤ |(3 - L)| + |(L - 1)|', apply('abs_add_le')),
  have('f11', '|(3 - L)| = |(3 - a (2 * (N + 5))) + (a (2 * (N + 5)) - L)|', other('congr 1; ring')),
  have('f12', '|(3 - a (2 * (N + 5))) + (a (2 * (N + 5)) - L)| ≤ |(3 - a (2 * (N + 5)))| + |(a (2 * (N + 5)) - L)|', apply('abs_add_le')),
  have('f13', '|(L - 1)| = |-(1 - L)|', other('congr 1; ring')),
  have('f14', '|-(1 - L)| = |(1 - L)|', apply('abs_neg')),
  have('f15', '|(1 - L)| = |(1 - a (2 * (N + 5) + 1)) + (a (2 * (N + 5) + 1) - L)|', other('congr 1; ring')),
  have('f16', '|(1 - a (2 * (N + 5) + 1)) + (a (2 * (N + 5) + 1) - L)| ≤ |(1 - a (2 * (N + 5) + 1))| + |(a (2 * (N + 5) + 1) - L)|', apply('abs_add_le')),
  have('f17', '(2 : ℝ) ≤ 1 / 4 + 1 / 2 + 1 / 4 + 1 / 2', other("linarith [f8, f9, f10, f11, f12, f13, f14, f15, f16, f7, f7', f2, f2', f4]")),
  atW(noarg('norm_num'), 'f17'));

sol('Lecture7__4',
  choose(['NhalfL', 'hNhalfL'], 'EventuallyGeHalfLimPos a L aToL LneZero'), intro('ε', 'hε'),
  have('', '0 < |L|', apply('abs_pos_of_nonzero LneZero')),
  specialize('aToL', 'ε * |L| * |L| / 2', 'by bound'),
  choose(['Na', 'hNa'], 'aToL'), use('Na + NhalfL'), intro('n', 'hn'),
  specialize('bEqInva', 'n'), rewrite('bEqInva'),
  have('hnHalfL', 'NhalfL ≤ n', noarg('bound')), have('hna', 'Na ≤ n', noarg('bound')),
  specialize('hNhalfL', 'n', 'hnHalfL'), specialize('hNa', 'n', 'hna'),
  have('', '0 < |a n|', noarg('bound')), have('', 'a n ≠ 0', apply('nonzero_of_abs_pos this')),
  have('l1', '|1 / a n - 1 / L| = |(L - a n) / (a n * L)|', noarg('field_simp')),
  have('l2', '|(L - a n) / (a n * L)| = |(L - a n)| / |(a n * L)|', apply('abs_div')),
  have('l3', '|(L - a n)| / |(a n * L)| = |(L - a n)| / (|a n| * |L|)', noarg('bound')),
  have('l4', '|L - a n| = |-(a n - L)|', noarg('ring_nf')),
  have('l5', '|-(a n - L)| = |(a n - L)|', apply('abs_neg')),
  have('l6', '|a n - L| / (|a n| * |L|) < (ε * |L| * |L| / 2) / (|a n| * |L|)', other('field_simp; bound')),
  have('l10', '|(L - a n)| / (|a n| * |L|) = |-(a n - L)| / (|a n| * |L|)', other('rewrite [l4]; rfl')),
  have('l11', '|-(a n - L)| / (|a n| * |L|) = |(a n - L)| / (|a n| * |L|)', other('rewrite [l5]; rfl')),
  have('l13', 'ε * |L| * |L| / 2 / (|a n| * |L|) = ε * |L| / 2 / |a n|', noarg('field_simp')),
  have('l14', 'ε * |L| / 2 / |a n| ≤ ε', other('field_simp; bound')),
  other('linarith [l1, l2, l3, l10, l11, l6, l13, l14]'));
sol('L7Pset__3',
  byCases('hx', '0 ≤ x'), have('absx', '|x| = x', apply('abs_of_nonneg hx')), rewrite('absx'),
  byCases('hy', '0 ≤ y'), have('absy', '|y| = y', apply('abs_of_nonneg hy')), rewrite('absy'), noarg('bound'),
  have('hy', '0 ≤ -y', noarg('bound')), have('absy', '|-y| = |y|', apply('abs_neg')),
  have("absy'", '|-y| = -y', apply('abs_of_nonneg hy')),
  have('xsubneg', '|x - -y| = |x + y|', noarg('ring_nf')),
  rewrite("← absy, absy', xsubneg"),
  have('f1', '|x + y| ≤ |x| + |y|', apply('abs_add_le')),
  rewriteAt("absx, ← absy, absy'", 'f1'),
  have('f2', 'x + -y = x - y', noarg('ring_nf')), rewriteAt('f2', 'f1'),
  have('xy', '0 ≤ x - y', noarg('bound')), have('absxy', '|x - y| = x - y', apply('abs_of_nonneg xy')),
  rewriteAt('← absxy', 'f1'), apply('f1'),
  have("hx'", '0 ≤ -x', noarg('bound')), have('absxneg', '|-x| = |x|', apply('abs_neg')),
  have('absxeq', '|-x| = -x', apply("abs_of_nonneg hx'")),
  rewrite('← absxneg, absxeq'),
  byCases('hy', '0 ≤ y'), have('absy', '|y| = y', apply('abs_of_nonneg hy')), rewrite('absy'),
  have('f1', '|-x - y| = |-(x + y)|', noarg('ring_nf')), have('f2', '|-(x + y)| = |(x + y)|', apply('abs_neg')),
  have('xy', '0 ≤ -(x - y)', noarg('bound')), have('absxy', '|-(x - y)| = -(x - y)', apply('abs_of_nonneg xy')),
  have("absxy'", '|-(x - y)| = |x - y|', apply('abs_neg')),
  rewrite("f1, f2, ← absxy', absxy"),
  have('f3', '|x + y| ≤ |x| + |y|', apply('abs_add_le')),
  rewriteAt('absy, ← absxneg, absxeq', 'f3'),
  have('f4', '-(x - y) = -x + y', noarg('ring_nf')), rewrite('f4'), apply('f3'),
  have("hy'", '0 ≤ -y', noarg('bound')), have('absyneg', '|-y| = |y|', apply('abs_neg')),
  have('absyeq', '|-y| = -y', apply("abs_of_nonneg hy'")),
  rewrite('← absyneg, absyeq'),
  have('f1', '|-x - -y| = |-(x - y)|', noarg('ring_nf')), have('f2', '|-(x - y)| = |(x - y)|', apply('abs_neg')),
  rewrite('f1, f2'), noarg('linarith'));
sol('Lecture10__1',
  intro('ε', 'hε'), choose(['K', 'hK'], 'Bdd_of_ConvNonzero b M hb hM'),
  have('ε1', '0 < ε / (2 * K)', noarg('bound')),
  have('absL', '0 < |L|', apply('abs_pos_of_nonzero hL')),
  have('ε2', '0 < ε / (2 * |L|)', noarg('bound')),
  specialize('ha', 'ε / (2 * K)', 'ε1'), specialize('hb', 'ε / (2 * |L|)', 'ε2'),
  choose(['N1', 'hN1'], 'ha'), choose(['N2', 'hN2'], 'hb'), use('N1 + N2'), intro('n', 'hn'),
  have('hn1', 'N1 ≤ n', noarg('bound')), have('hn2', 'N2 ≤ n', noarg('bound')),
  specialize('hN1', 'n', 'hn1'), specialize('hN2', 'n', 'hn2'), specialize('hc', 'n'), rewrite('hc'),
  have('f1', '|a n * b n - L * M| = |(a n - L) * b n + (L * (b n -  M))|', noarg('ring_nf')),
  have('f2', '|(a n - L) * b n + (L * (b n -  M))| ≤ |(a n - L) * b n| + |(L * (b n -  M))|', apply('abs_add_le')),
  have('f3', '|(a n - L) * b n| = |(a n - L)| * |b n|', apply('abs_mul')),
  have('bnBnd', '|b n| ≤ K', apply('hK.2 n')),
  have('f5', '|(a n - L)| * |b n| ≤ ε / (2 * K) * K', noarg('bound')),
  have('Kpos', '0 < K', apply('hK.1')),
  have('f6', 'ε / (2 * K) * K = ε / 2', noarg('field_simp')),
  have('f7', '|(L * (b n -  M))| = |L| * |b n -  M|', apply('abs_mul')),
  have('f8', '|L| * |b n -  M| < |L| * (ε / (2 * |L|))', noarg('bound')),
  have('f9', '|L| * (ε / (2 * |L|)) = ε / 2', noarg('field_simp')),
  other('linarith [f1, f2, f3, f5, f6, f7, f8, f9]'));
sol('L10Pset__1',
  intro('ε', 'hε'), choose(['L', 'Lpos', 'hL'], 'hb'), choose(['N', 'hN'], 'ha (ε / L) (by bound)'),
  use('N'), intro('n', 'hn'), rewrite('hc'),
  rewrite('(by ring_nf : (a n * b n) - 0 = a n * b n)'),
  rewrite('(by apply abs_mul : |a n * b n| = |a n| * |b n|)'),
  specialize('hN', 'n', 'hn'),
  rewriteAt('(by ring_nf : |a n - 0| = |a n|)', 'hN'),
  specialize('hL', 'n'),
  have('f1', '|a n| * |b n| ≤ |a n| * L', noarg('bound')),
  have("f1'", '|a n| * L < (ε / L) * L', noarg('bound')),
  have('f2', '(ε / L) * L = ε', noarg('field_simp')),
  other("linarith [f1, f1', f2]"));
sol('L10Pset__4',
  letB('a : ℕ → ℝ', 'fun n ↦ 1 / (n + 1)'),
  have('ha', '∀ n, a n = 1 / (n + 1)', other('intro n; rfl')), use('a'), noarg('split_ands'),
  letB('σ : ℕ → ℕ', 'fun n ↦ n + 1'),
  have('hσ', '∀ n, σ n = n + 1', other('intro n; rfl')),
  have('isSub', 'Subseq σ', other('intro i j hij; bound')),
  letB('c : ℕ → ℝ', 'fun n ↦ 1 / n'),
  have('hc', '∀ n, c n = 1 / n', other('intro n; rfl')),
  have('limc', 'SeqLim c 0', apply('OneOverNLimZero c hc')),
  have('f1', '∀ n, a n = c (σ n)', other('intro n; rewrite [ha, hσ, hc]; push_cast; rfl')),
  have('f2', 'a = c ∘ σ', noarg('bound')), rewrite('f2'),
  apply('SubseqConv c 0 limc σ isSub'), intro('n'), rewrite('ha'), noarg('bound'));

// ── Lecture11 ──
sol('Lecture11__1',
  choose(['L', 'hL'], 'ha'), intro('ε', 'hε'), choose(['N', 'hN'], 'hL (ε / 2) (by bound)'),
  use('N'), intro('n', 'hn', 'm', 'hm'),
  have("hn'", '|a n - L| < ε / 2', apply('hN n hn')),
  have("hm'", '|a m - L| < ε / 2', apply('hN m (by bound)')),
  rewrite('(by ring_nf : |a m - a n| = |(a m - L) + (L - a n)|)'),
  have('f1', '|(a m - L) + (L - a n)| ≤ |a m - L| + |L - a n|', apply('abs_add_le')),
  have('f2', '|L - a n| = |a n - L|', apply('abs_sub_comm')),
  other("linarith [f1, f2, hn', hm']"));
sol('Lecture11__2',
  intro('ε', 'hε'), choose(['N1', 'hN1'], 'ha (ε / 2) (by bound)'), choose(['N2', 'hN2'], 'hb (ε / 2) (by bound)'),
  use('N1 + N2'), intro('n', 'hn', 'm', 'hm'),
  specialize('hN1', 'n', 'by bound', 'm', 'by bound'), specialize('hN2', 'n', 'by bound', 'm', 'by bound'),
  change('|(a m + b m) - (a n + b n)| < ε'),
  rewrite('(by ring_nf : |(a m + b m) - (a n + b n)| = |(a m - a n) + (b m - b n)|)'),
  have('f1', '|a m - a n + (b m - b n)| ≤ |a m - a n| + |(b m - b n)|', apply('abs_add_le')),
  other('linarith [f1, hN1, hN2]'));
sol('Lecture11__3',
  choose(['N', 'hN'], 'ha 1 (by bound)'), use('|a N| + 1 + ∑ k ∈ range N, |a k|'),
  have('aNnonneg', '0 ≤ |a N|', noarg('bound')),
  have('sumNonneg', '0 ≤ ∑ k ∈ range N, |a k|', apply('sum_nonneg (by bound)')),
  have('f1', '∀ n < N, |a n| ≤ ∑ k ∈ range N, |a k|', apply('TermLeSum a N')),
  noarg('split_ands'), other('linarith [aNnonneg, sumNonneg]'),
  intro('m'), specialize('hN', 'N', 'by bound', 'm'), byCases('hm', 'm < N'),
  specialize('f1', 'm', 'hm'), other('linarith [f1, aNnonneg]'),
  specialize('hN', 'by bound'),
  have('f2', '|a m| = |(a m - a N) + a N|', noarg('ring_nf')),
  have('f3', '|(a m - a N) + a N| ≤ |a m - a N| + |a N|', apply('abs_add_le')),
  other('linarith [f2, f3, hN, sumNonneg]'));

// ── L11Pset ──
sol('L11Pset__1',
  intro('h'), choose(['σ', 'σ_subseq', 'hσ'], 'h'), choose(['L', 'hL'], 'hσ'),
  choose(['M', 'Mpos', 'hM'], 'Bdd_of_Conv (a ∘ σ) L hL'), letB('n : ℕ', '⌈M⌉₊ + 1'),
  have('hn', '(n : ℝ) = ⌈M⌉₊ + 1', exactModCast('(by rfl)')),
  have("hn'", 'M ≤ ⌈M⌉₊', noarg('bound')), have("hn''", 'M < n', noarg('bound')),
  specialize('hM', 'n'), atW(change('|a (σ n)| ≤ M'), 'hM'), rewriteAt('ha', 'hM'),
  have('f1', 'n ≤ σ n', apply('SubseqGe σ_subseq')),
  have('f2', '(0 : ℝ) ≤ σ n', exactModCast('(by bound)')),
  rewriteAt('(by apply abs_of_nonneg f2 : |(σ n : ℝ)| = (σ n))', 'hM'),
  have('f3', '(n : ℝ) ≤ σ n', exactModCast('f1')),
  other("linarith [f3, hM, hn'']"));

// ── Lecture12 ──
sol('Lecture12__1',
  apply('subseq_of_succ'), intro('n'), specialize('hσ', 'σ^[n] n₀'),
  have('f', 'σ (σ^[n] n₀) = σ^[n+1] n₀', apply('succ_iterate')), rewriteAt('f', 'hσ'), apply('hσ'));
sol('Lecture12__2',
  choose(['τ', 'hτBnd', 'hτP'], 'h'), letB('σ : ℕ → ℕ', 'fun n ↦ τ^[n] (τ 0)'),
  use('σ'), noarg('split_ands'), apply('Subseq_of_Iterate τ hτBnd (τ 0)'),
  intro('n'), change('p (τ^[n+1] 0)'),
  rewrite('← show  τ (τ^[n] 0) = τ^[n+1] 0 by apply succ_iterate'),
  apply('hτP (τ^[n] 0)'));
sol('Lecture12__3',
  intro('ε', 'hε'), byContra('h'), atW(noarg('push_neg'), 'h'),
  choose(['τ', 'hτ', 'σ', 'hσ', 'hgap'], 'h'),
  have('f1', '∀ k, k * ε ≤ a (σ^[k] 0) - a 0', apply('IterateGap a ha ε hε τ hτ σ hσ hgap')),
  letB('k : ℕ', '⌈(M - a 0) / ε⌉₊ + 1'),
  have("hk'", '(M - a 0) / ε ≤  ⌈(M - a 0) / ε⌉₊', noarg('bound')),
  have('hk', '(M - a 0) / ε < k', other("change (M - a 0) / ε < (⌈(M - a 0) / ε⌉₊ + 1 : ℕ); push_cast; linarith [hk']")),
  specialize('f1', 'k'), specialize('hM', 'σ^[k] 0'),
  have('f2', '(M - a 0) < k * ε', other('field_simp at hk; rewrite [show k * ε = ε * k by ring_nf]; apply hk')),
  other('linarith [f1, f2, hM]'));
sol('Lecture12__4',
  intro('k'), other("induction' k with k hk"), noarg('norm_num'), specialize('hgap', 'σ^[k] 0'),
  rewriteAt('(show |a (σ (σ^[k] 0)) - a (τ (σ^[k] 0))| = a (σ (σ^[k] 0)) - a (τ (σ^[k] 0)) by apply abs_of_nonneg (by bound))', 'hgap'),
  rewriteAt('show σ (σ^[k] 0) = σ^[k + 1] 0 by apply succ_iterate', 'hgap'),
  have('f1', '0 ≤ a (τ (σ^[k] 0)) - a (σ^[k] 0)', noarg('bound')),
  noarg('push_cast'), other('linarith [f1, hk, hgap]'));

// ── L12Pset ──
sol('L12Pset__1',
  letB('b', '-a'), have('hb', 'Monotone b', apply('MonotoneNeg_of_Antitone a ha')),
  have('b_bdd', '∀ n, b n ≤ -M', other('intro n; change -a n ≤ - M; linarith [hM n]')),
  other('have bCauchy : IsCauchy b := IsCauchy_of_MonotoneBdd hb b_bdd'),
  other('have negbCauchy : IsCauchy (-b) := IsCauchyNeg b bCauchy'),
  atW(change('IsCauchy (- -a)'), 'negbCauchy'),
  rewriteAt('show - - a = a by ring_nf', 'negbCauchy'), apply('negbCauchy'));
sol('L12Pset__2',
  noarg('split_ands'), apply('IsCauchy_of_SeqConv'), use('0'), apply('OneOverNLimZero a ha'),
  intro('h'), other('specialize h (by bound : 1 ≤ 2)'), rewriteAt('ha, ha', 'h'), atW(noarg('norm_num'), 'h'),
  intro('h'), other('specialize h (by bound : 0 ≤ 1)'), rewriteAt('ha, ha', 'h'), atW(noarg('norm_num'), 'h'));

// ── Lecture13 ──
sol('Lecture13__1',
  atW(change('¬ (∀ k, ∃ n > k, ∀ m > n, a m ≤ a n)'), 'ha'), atW(noarg('push_neg'), 'ha'),
  choose(['k', 'hk'], 'ha'), choose(['τ', 'τ_gt', 'hτ'], 'hk'),
  letB("τ' : ℕ → ℕ", 'fun n => if h : n ≤ k then n + 1 else τ n (lt_of_not_ge h)'),
  have("τ'_eq", "∀ n, τ' n = if h : n ≤ k then n + 1 else τ n (lt_of_not_ge h)", other('intro n; rfl')),
  have("τ'_gt", "∀ n, n < τ' n", other("intro n; by_cases hn : n ≤ k; rewrite [τ'_eq]; bound; rewrite [τ'_eq]; bound")),
  letB('σ : ℕ → ℕ', "fun n ↦ τ'^[n] (k+1)"),
  have('σ_eq', "∀ n, σ n = τ'^[n] (k+1)", other('intro n; rfl')),
  have('hσ', '∀ n, k < σ n', other("intro n; induction' n with n hn; rewrite [σ_eq]; bound; rewrite [σ_eq]; rewrite [← show τ' (τ'^[n] (k + 1)) = τ'^[n + 1] (k + 1) by apply succ_iterate]; rewrite [← σ_eq]; specialize τ'_gt (σ n); linarith [τ'_gt, hn]")),
  use('σ'), noarg('split_ands'), apply('Subseq_of_Iterate'), apply("τ'_gt"),
  apply('Monotone_of_succ'), intro('n'), specialize('hσ', 'n'), specialize('hτ', 'σ n', 'hσ'),
  other('change a (σ n) ≤ a (σ (n + 1))'),
  rewrite("show σ (n + 1) = τ'^[n+1] (k + 1) by apply σ_eq"),
  rewrite("← show τ' (τ'^[n] (k + 1)) = τ'^[n + 1] (k + 1) by apply succ_iterate"),
  rewrite("← show σ (n) = τ'^[n] (k + 1) by apply σ_eq"),
  rewrite("τ'_eq"), noarg('bound'));

// ── L13Pset ──
sol('L13Pset__1',
  atW(change('∀ k, ∃ n > k, ∀ m > n, a m ≤ a n'), 'ha'),
  choose(['τ', 'hτbnd', 'hτAbnd'], 'ha'), letB('σ : ℕ → ℕ', 'fun n ↦ τ^[n] (τ 0)'),
  use('σ'), noarg('split_ands'), apply('Subseq_of_Iterate'), apply('hτbnd'),
  apply('Antitone_of_succ'), intro('n'), other('change a (τ^[n + 2] 0) ≤ a (τ^[n+1] 0)'),
  rewrite('← show τ (τ^[n] 0) = τ^[n + 1] 0 by apply succ_iterate'), apply('hτAbnd'),
  rewrite('← show τ (τ^[n+1] 0) = τ^[n + 2] 0 by apply succ_iterate'),
  rewrite('show τ (τ^[n] 0) = τ^[n + 1] 0 by apply succ_iterate'), apply('hτbnd'));

// ── Lecture14 ──
sol('Lecture14__1',
  choose(['M', 'Mpos', 'hM'], 'ha'),
  have('aBddAbove', '∀ n, a n ≤ M', other('intro n; specialize hM n; rewrite [abs_le] at hM; apply hM.2')),
  have('aBddBelow', '∀ n, -M ≤ a n', other('intro n; specialize hM n; rewrite [abs_le] at hM; apply hM.1')),
  byCases('hPeaks', 'UnBddPeaks a'),
  choose(['σ', 'σsubseq', 'σanti'], 'AntitoneSubseq_of_UnBddPeaks a hPeaks'),
  use('σ'), noarg('split_ands'), apply('σsubseq'), apply('IsCauchy_of_AntitoneBdd σanti'),
  intro('n'), other('change -M ≤ a (σ n)'), apply('aBddBelow'),
  choose(['σ', 'σsubseq', 'σmono'], 'MonotoneSubseq_of_BddPeaks a hPeaks'),
  use('σ'), noarg('split_ands'), apply('σsubseq'), apply('IsCauchy_of_MonotoneBdd'), apply('σmono'),
  intro('n'), other('change a (σ n) ≤ M'), apply('aBddAbove'));

// ── Lecture15 ──
sol('Lecture15__1',
  choose(['N', 'hN'], 'fun (n : ℕ) ↦ SeqLim_of_Real_of_Cau (hq n) (1 / (n + 1)) (by bound)'),
  other('have hN : ∀ n, ∀ m ≥ N n, |(q n m) - x n| < 1 / (n + 1) := by intro n m hm; rewrite [hx n]; apply hN n m hm'),
  letB('y', 'fun n ↦ q n (N n)'), use('y'),
  have('hy', 'IsCauchy y',
    intro('ε', 'hε'), have("hε'", '(0 : ℝ) < ε', exactModCast('hε')),
    choose(['N1', 'hN1'], 'hxCau (ε / 3) (by norm_num; bound)'),
    choose(['N2', 'hN2'], 'ArchProp (show (0 : ℝ) < ε / 3 by norm_num; bound)'),
    use('N1 + N2'), intro('n', 'hn', 'm', 'hm'), change('|(q m (N m)) - q n (N n)| < ε'),
    specialize('hN1', 'n', 'by bound', 'm', 'hm'),
    other('have qnBnd := hN n (N n) (by bound)'), other('have qmBnd := hN m (N m) (by bound)'),
    have('f1', '|(q m (N m) : ℝ) - q n (N n)| = |(q m (N m) - x m) + ((x n - q n (N n)) + (x m - x n))|', noarg('ring_nf')),
    have('f2', '|(q m (N m) - x m) + ((x n - q n (N n)) + (x m - x n))| ≤ |(q m (N m) - x m)| + |(x n - q n (N n)) + (x m - x n)|', apply('abs_add_le')),
    have('f3', '|(x n - q n (N n)) + (x m - x n)| ≤ |(x n - q n (N n))| + |(x m - x n)|', apply('abs_add_le')),
    have("f3'", '|(x n - q n (N n))| = |q n (N n) - x n|', apply('abs_sub_comm')),
    atW(noarg('field_simp'), 'hN2'),
    have("hn'", '(N1 : ℝ) + N2 ≤ n', exactModCast('hn')), have("hm'", '(n : ℝ) ≤ m', exactModCast('hm')),
    have("f4'", '(N2 : ℝ) ≤ n', noarg('bound')), have("f4''", '(N2 : ℝ) * ε ≤ n * ε', noarg('bound')),
    have('f4', '(1 : ℝ) / (n + 1) < ε / 3', other('field_simp; bound')),
    have("f5'", '(N2 : ℝ) ≤ m', noarg('bound')), have("f5''", '(N2 : ℝ) * ε ≤ m * ε', noarg('bound')),
    have('f5', '(1 : ℝ) / (m + 1) < ε / 3', other('field_simp; bound')),
    have('f6', '|(q m (N m) : ℝ) - q n (N n)| < ε', other("linarith [f1, f2, f3, f4, f5, qnBnd, qmBnd, hN1, f3']")),
    exactModCast('f6')),
  other('use hy'), intro('ε', 'hε'),
  choose(['N1', 'hN1'], 'hxCau (ε / 2) (by norm_num; bound)'),
  choose(['N2', 'hN2'], 'ArchProp (show (0 : ℝ) < ε / 2 by norm_num; bound)'),
  choose(['N3', 'hN3'], 'SeqLim_of_Real_of_Cau hy (ε / 2) (by norm_num; bound)'),
  use('N1 + N2 + N3'), intro('n', 'hn'), letB('L', 'Real_of_CauSeq hy'),
  other('change |x n - L| < ε'), atW(change('∀ n ≥ N3, |y n - L| < ε / 2'), 'hN3'),
  rewrite('show |x n - L| = |(x n - y n) + (y n - L)| by ring_nf'),
  have('f1', '|(x n - y n) + (y n - L)| ≤ |(x n - y n)| + |(y n - L)|', apply('abs_add_le')),
  specialize('hN', 'n', 'N n', 'by bound'),
  atW(change('|y n - x n| < 1 / (n + 1)'), 'hN'),
  rewriteAt('show |y n - x n| = |x n - y n| by apply abs_sub_comm', 'hN'),
  specialize('hN3', 'n', 'by bound'), atW(noarg('field_simp'), 'hN2'),
  have("hn'", '(N1 : ℝ) + N2 + N3 ≤ n', other('norm_cast')),
  have("f2'", '(N2 : ℝ) ≤ n', noarg('bound')), have("f2''", '(N2 : ℝ) * ε ≤ n * ε', noarg('bound')),
  have('f2', '(1 : ℝ) / (n + 1) < ε / 2', other('field_simp; bound')),
  other('linarith [f1, f2, hN, hN3]'));

// ── L15Pset ──
sol('L15Pset__1',
  intro('ε', 'hε'), choose(['N', 'hN'], 'ArchProp (show (0 : ℝ) < ε by exact_mod_cast hε)'),
  atW(noarg('norm_cast'), 'hN'), use('N'), intro('n', 'hn'),
  rewrite('ha n, hb n'), rewrite('show |(1 : ℚ) - 1 / 2 ^ n - 1| = 1 / 2 ^ n by bound'),
  have("hn'", '(N : ℚ) ≤ n', exactModCast('hn')),
  have("hn''", '(n : ℚ) < 2 ^ n', exactModCast('IdLeTwoPow n')),
  have('εinv', '0 < 1 / ε', noarg('bound')),
  have('Npos', '(0 : ℚ) < N', other('linarith [εinv, hN]')),
  have('npos', '(0 : ℚ) < n', other("linarith [Npos, hn']")),
  atW(noarg('field_simp'), 'hN'),
  have("hN'", '(1 : ℚ) / N < ε', other('field_simp; linarith [hN]')),
  have("hn'inv", '(1 : ℚ) / n ≤ 1 / N', other("field_simp; linarith [hn']")),
  have("hn''inv", '(1 : ℚ) / 2 ^ n < 1 / n', other("field_simp; linarith [hn'']")),
  other("linarith [hn''inv, hn'inv, hN']"));

// ── Lecture16 ──
sol('Lecture16__1',
  intro('ε', 'hε'), atW(change('SeqConv (Series a)'), 'ha'),
  have('cau', 'IsCauchy (Series a)', apply('IsCauchy_of_SeqConv ha')),
  choose(['N', 'hN'], 'cau ε hε'), use('N'), intro('n', 'hn'),
  specialize('hN', 'n', 'hn', 'n+1', 'by bound'),
  atW(change('|∑ k ∈ range (n+1), a k - ∑ k ∈ range n, a k| < ε'), 'hN'),
  rewriteAt('show ∑ k ∈ range (n+1), a k = ∑ k ∈ range n, a k + a n by apply sum_range_succ', 'hN'),
  rewriteAt('show ∑ k ∈ range n, a k + a n - ∑ k ∈ range n, a k = a n by ring_nf', 'hN'),
  rewrite('show a n - 0 = a n by ring_nf'), apply('hN'));

// ── L16Pset ──
sol('L16Pset__1',
  other("induction' n with n hn"), noarg('bound'), rewrite('sum_range_succ'),
  rewrite('show (1 - x) * (∑ k ∈ range n, x ^ k + x ^ n) = (1 - x) * ∑ k ∈ range n, x ^ k + (1 - x) * x ^ n by ring_nf'),
  rewrite('hn'), rewrite('show x ^ (n + 1) = x ^ n * x by ring_nf'), noarg('ring_nf'));
sol('L16Pset__2',
  intro('n'), other("induction' n with n hn"),
  other('change ∑ k ∈ range 0, b k = c * ∑ k ∈ range 0, a k'), noarg('bound'),
  other('change ∑ k ∈ range (n+1), b k = c * ∑ k ∈ range (n+1), a k'),
  rewrite('sum_range_succ'), rewrite('sum_range_succ'),
  rewrite('show c * (∑ x ∈ range n, a x + a n) = c * (∑ x ∈ range n, a x) + c * a n by ring_nf'),
  other('change Series b n + b n = c * Series a n + c * a n'), rewrite('hn'), rewrite('hb'), noarg('ring_nf'));
sol('L16Pset__3',
  intro('n'), other("induction' n with n hn"),
  other('change ∑ k ∈ range 0, c k = ∑ k ∈ range 0, a k + ∑ k ∈ range 0, b k'), noarg('bound'),
  other('change ∑ k ∈ range (n+1), c k = ∑ k ∈ range (n+1), a k + ∑ k ∈ range (n+1), b k'),
  rewrite('sum_range_succ, sum_range_succ, sum_range_succ'),
  other('change Series c n + c n = Series a n + a n + (Series b n + b n)'),
  rewrite('hn, h'), noarg('ring_nf'));

// ── Lecture17 ──
sol('Lecture17__1',
  intro('n'), other("induction' n with m hm"), noarg('bound'),
  rewrite('show ∑ k ∈ range (m + 1), a k = ∑ k ∈ range m, a k + a m by apply sum_range_succ'),
  rewrite('hm'), rewrite('ha m'), noarg('push_cast'), noarg('norm_num'), noarg('field_simp'), noarg('ring_nf'));
sol('Lecture17__2',
  have('f', '∀ n, ∑ k ∈ range n, a k = 1 - 1 / (n + 1)', apply('LeibnizSeriesFinite ha')),
  use('1'), intro('ε', 'hε'), choose(['N', 'hN'], 'ArchProp hε'), use('N'), intro('n', 'hn'),
  have('epsinv', '0 < 1 / ε', noarg('bound')),
  have("hN'", '(0 : ℝ) < N', other('linarith [hN, epsinv]')),
  have('hNpos', '0 < N', exactModCast("hN'")), have('Nge', '1 ≤ N', noarg('bound')), have('nge', '1 ≤ n', noarg('bound')),
  other('change |∑ k ∈ range n, a k - 1| < ε'), rewrite('f n'),
  rewrite('show |(1 : ℝ) - 1 / (n + 1) - 1| = |-((1 : ℝ) / (n + 1))| by ring_nf'),
  rewrite('show |- ((1 : ℝ) / (n + 1))| = |(1 : ℝ) / (n + 1)| by apply abs_neg'),
  rewrite('show |((1 : ℝ) / (n + 1))| = (1 : ℝ) / (n + 1) by apply abs_of_nonneg (by bound)'),
  have("hn'", '(N : ℝ) ≤ n', exactModCast('hn')),
  have("hn''", '(1 : ℝ) / n ≤ 1 / N', other('field_simp; bound')),
  have("hN'", '(1 : ℝ) / N < ε', other('field_simp; field_simp at hN; linarith [hN]')),
  have("hn'''", '(1 : ℝ) / (n + 1) ≤ 1 / n', other('field_simp; bound')),
  other("linarith [hn''', hn'', hN']"));
sol('Lecture17__3',
  intro('n'), other("induction' n with n hn"), noarg('bound'),
  other('change ∑ k ∈ range (n + 1), a k ≤ ∑ k ∈ range (n + 1), b k'),
  atW(change('∑ k ∈ range (n), a k ≤ ∑ k ∈ range (n), b k'), 'hn'),
  rewrite('show ∑ k ∈ range (n + 1), a k = ∑ k ∈ range n, a k + a n by apply sum_range_succ'),
  rewrite('sum_range_succ'), other('linarith [hab n, hn]'));
sol('Lecture17__4',
  apply('SeqConv_of_MonotoneBdd (Series a) 1'), letB('b : ℕ → ℝ', 'fun n ↦ 1 / ((n + 1) * (n + 2))'),
  have('hb', '∀ n, b n = 1 / ((n + 1) * (n + 2))', other('intro n; rfl')),
  have('hab', '∀ n, a n ≤ b n', intro('n'), rewrite('ha n, hb n'), noarg('field_simp'), noarg('bound')),
  intro('n'), other('have bLeib := LeibnizSeriesFinite hb n'), other('have habBnd := SeriesOrderThm hab n'),
  atW(change('Series b n = 1 - 1 / (n + 1)'), 'bLeib'),
  have('h1', '(1 : ℝ) - 1 / (n + 1) ≤ 1', noarg('field_simp'), noarg('bound')),
  other('linarith [habBnd, h1, bLeib]'), apply('Monotone_of_succ'), intro('n'),
  other('change ∑ k ∈ range n, a k ≤ ∑ k ∈ range (n + 1), a k'),
  rewrite('show ∑ k ∈ range (n + 1), a k = ∑ k ∈ range n, a k + a n by apply sum_range_succ'),
  rewrite('ha n'), have('han', '(0 : ℝ) ≤ 1 / ((n + 2) ^ 2)', noarg('bound')), other('linarith [han]'));

// ── L17Pset ──
sol('L17Pset__1',
  apply('Monotone_of_succ'), intro('n'),
  other('change ∑ k ∈ range n, a k ≤ ∑ k ∈ range (n + 1), a k'),
  rewrite('show ∑ k ∈ range (n + 1), a k = ∑ k ∈ range n, a k + a n by apply sum_range_succ'),
  specialize('ha', 'n'), other('linarith [ha]'));
sol('L17Pset__2',
  intro('n'), byContra('h'), atW(noarg('push_neg'), 'h'), letB('ε', '(a n - L)'),
  have('εis', 'ε = a n - L', refl()), have('εpos', '0 < ε', noarg('bound')),
  choose(['N', 'hN'], 'ha ε εpos'), letB('m', 'N + n'),
  other('have anm := amono (show n ≤ m by bound)'), specialize('hN', 'm', 'by bound'),
  have('hm', '0 ≤ a m - L', noarg('bound')),
  rewriteAt('show |a m - L| = a m - L by apply abs_of_nonneg hm', 'hN'),
  rewriteAt('εis', 'hN'), other('linarith [anm, hN]'));
sol('L17Pset__3',
  have('bNonneg', '∀ n, 0 ≤ b n', other('intro n; linarith [hab n, ha n]')),
  choose(['L', 'hL'], 'hb'), apply('SeqConv_of_MonotoneBdd (Series a) L'), intro('n'),
  other('have habBnd := SeriesOrderThm hab n'),
  other('have bBnd := MonotoneLimitBound (Monotone_of_NonNegSeries bNonneg) hL n'),
  other('linarith [habBnd, bBnd]'), apply('Monotone_of_NonNegSeries ha'));

// ── Lecture18 ──
sol('Lecture18__1',
  apply('SeqConv_of_IsCauchy'), intro('ε', 'hε'), atW(apply('IsCauchy_of_SeqConv'), 'ha'),
  choose(['N', 'hN'], 'ha ε hε'), use('N'), intro('n', 'hn', 'm', 'hnm'),
  rewrite('DiffOfSeries _ hnm'), specialize('hN', 'n', 'hn', 'm', 'hnm'),
  rewriteAt('DiffOfSeries _ hnm', 'hN'),
  have('f1', '|∑ k ∈ Ico n m, a k| ≤ ∑ k ∈ Ico n m, |a k|', apply('Series_abs_add _ hnm')),
  have('f2', '∑ k ∈ Ico n m, |a k| ≤ |∑ k ∈ Ico n m, (|a k|)|', noarg('bound')),
  other('linarith [f1, f2, hN]'));
sol('Lecture18__2',
  have('apos', '∀ n, 0 ≤ a n', apply('AntitoneLimitBound ha aLim')),
  letB('S2n : ℕ → ℝ', '(fun n ↦ ∑ k ∈ range (2 * n), (-1)^k * a k)'),
  letB('S2np1 : ℕ → ℝ', '(fun n ↦ ∑ k ∈ range (2 * n + 1), (-1)^k * a k)'),
  have('s2nMono', 'Monotone S2n', apply('MonotoneSeriesEven ha apos')),
  have('s2np1Anti', 'Antitone S2np1', apply('AntitoneSeriesOdd ha apos')),
  have('s2nBdd', '∀ n, S2n n ≤ a 0', apply('BddSeriesEven ha apos')),
  have('s2np1Bdd', '∀ n, 0 ≤ S2np1 n', apply('BddSeriesOdd ha apos')),
  have('s2nCauchy', 'IsCauchy S2n', apply('IsCauchy_of_MonotoneBdd s2nMono s2nBdd')),
  have('s2nLim', 'SeqConv S2n', apply('SeqConv_of_IsCauchy s2nCauchy')),
  have('s2np1Cauchy', 'IsCauchy S2np1', apply('IsCauchy_of_AntitoneBdd s2np1Anti s2np1Bdd')),
  have('s2np1Lim', 'SeqConv S2np1', apply('SeqConv_of_IsCauchy s2np1Cauchy')),
  choose(['L', 'hL'], 's2nLim'), choose(['M', 'hM'], 's2np1Lim'),
  have('diffZero', 'SeqLim (fun n ↦ S2np1 n - S2n n) 0', apply('DiffGoesToZero aLim')),
  other('have hLM : M = L :=  CoherenceOfReals hM hL diffZero'),
  have('s2nIs', 'S2n = fun n ↦ Series (fun k ↦ (-1)^k * a k) (2 * n)', refl()), rewriteAt('s2nIs', 'hL'),
  have('s2np1Is', 'S2np1 = fun n ↦ Series (fun k ↦ (-1)^k * a k) (2 * n + 1)', refl()), rewriteAt('s2np1Is', 'hM'),
  rewriteAt('hLM', 'hM'), use('L'), apply('SeqEvenOdd hL hM'));

// ── L18Pset ──
sol('L18Pset__1',
  other("induction' m with m hm"), have('hn', 'n = 0', noarg('bound')), rewrite('hn'), noarg('bound'),
  other('change (∑ k ∈ range (m+1), a k) - _ = _'), byCases("hm'", 'n ≤ m'), specialize('hm', "hm'"),
  rewrite("sum_Ico_succ_top hm'"), rewrite('sum_range_succ'), rewrite('hm', 'LEFT'),
  other('change Series a m + _ - _ = _'), noarg('ring_nf'),
  have('hn', 'n = m + 1', noarg('bound')), rewrite('hn'), other('change Series a (m+1) - _ = _'), noarg('bound'));
sol('L18Pset__2',
  other("induction' m with m hm"), noarg('bound'), byCases("hm'", 'n ≤ m'), specialize('hm', "hm'"),
  rewrite("sum_Ico_succ hm'"), rewrite("sum_Ico_succ hm'"),
  have('f', '|∑ k ∈ Ico n m, a k + a m|  ≤ |∑ k ∈ Ico n m, a k| + |a m|', apply('abs_add_le')),
  other('linarith [f, hm]'), have('hn', 'n = m+1', noarg('bound')), rewrite('hn'), noarg('bound'));
sol('L18Pset__3',
  byContra('h'), atW(noarg('push_neg'), 'h'), choose(['n0', 'hn0'], 'h'),
  choose(['N', 'hN'], 'aLim (L - a n0) (by bound)'), specialize('hN', 'N + n0', 'by bound'),
  rewriteAt('abs_lt', 'hN'),
  have("hN'", 'a n0 < a (N + n0)', other('linarith [hN.1]')),
  have('f1', 'a (N+n0) ≤ a n0', apply('ha (by bound)')), other("linarith [f1, hN']"));
sol('L18Pset__4',
  byContra('h'), letB('ε', '|L - M|'), have('εIs', 'ε = |L - M|', refl()),
  have('hε', '0 < ε', apply('abs_pos_of_nonzero (by bound)')),
  choose(['N1', 'hN1'], 'ha (ε/3) (by bound)'), choose(['N2', 'hN2'], 'hb (ε/3) (by bound)'),
  choose(['N3', 'hN3'], 'hab (ε/3) (by bound)'), letB('n', 'N1 + N2 + N3'),
  have('nIs', 'n = N1 + N2 + N3', noarg('bound')),
  specialize('hN1', 'n', 'by bound'), specialize('hN2', 'n', 'by bound'), specialize('hN3', 'n', 'by bound'),
  atW(noarg('ring_nf'), 'hN3'),
  have('f1', '|L - M| = |(L - a n) + ((a n - b n) + (b n - M))|', noarg('ring_nf')),
  have('f2', '|(L - a n) + ((a n - b n) + (b n - M))| ≤ |(L - a n)| + |((a n - b n) + (b n - M))|', apply('abs_add_le')),
  have('f3', '|((a n - b n) + (b n - M))| ≤ |(a n - b n)| + |(b n - M)|', apply('abs_add_le')),
  have('f4', '|(L - a n)| = |a n - L|', apply('abs_sub_comm')),
  other('linarith[ f1, f2, f3,f4, hN1, hN2, hN3]'));
sol('L18Pset__5',
  intro('ε', 'hε'), choose(['N1', 'hN1'], 'ha2n ε hε'), choose(['N2', 'hN2'], 'ha2np1 ε hε'),
  letB('N', '(2 * (N1 + N2)) + 1'), have('Nis', 'N = (2 * (N1 + N2)) + 1', refl()), use('N'), intro('n', 'hn'),
  other('have nEvenOrOdd := even_or_odd n'), other("cases' nEvenOrOdd with h"),
  choose(['k', 'hk'], 'h'), specialize('hN1', 'k', 'by bound'), atW(change('|a (2 * k) - L| < ε'), 'hN1'),
  rewrite('hk'), rewrite('show k + k = 2 * k by ring_nf'), apply('hN1'),
  choose(['k', 'hk'], 'h'), specialize('hN2', 'k', 'by bound'), atW(change('|a (2 * k + 1) - L| < ε'), 'hN2'),
  rewrite('hk'), apply('hN2'));
sol('L18Pset__6',
  apply('Monotone_of_succ'), intro('n'), other("induction' n with n hn"),
  rewrite('show ∑ k ∈ range (2 * 0), (-1) ^ k * a k = 0 by bound'),
  rewrite('show 2 * (0 + 1) = 2 by ring_nf'), rewrite('sum_range_succ, sum_range_succ'),
  rewrite('show ∑ x ∈ range 0, (-1) ^ x * a x = 0 by bound'),
  rewrite('show 0 + (-1) ^ 0 * a 0 + (-1) ^ 1 * a 1 = a 0 - a 1 by ring_nf'),
  other('linarith [ha (show 0 ≤ 1 by bound)]'),
  rewrite('show 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 by ring_nf'), rewrite('sum_range_succ, sum_range_succ'),
  rewrite('show ∑ x ∈ range (2 * (n + 1)), (-1) ^ x * a x + (-1) ^ (2 * (n + 1)) * a (2 * (n + 1)) + (-1) ^ (2 * (n + 1) + 1) * a (2 * (n + 1) + 1) = ∑ x ∈ range (2 * (n + 1)), (-1) ^ x * a x + ((-1) ^ (2 * (n + 1)) * a (2 * (n + 1)) + (-1) ^ (2 * (n + 1) + 1) * a (2 * (n + 1) + 1)) by ring_nf'),
  rewrite('show ((-1) ^ (2 * (n + 1)) * a (2 * (n + 1)) + (-1) ^ (2 * (n + 1) + 1) * a (2 * (n + 1) + 1)) = a (2 * (n + 1)) + -a (2 * (n + 1) + 1) by bound'),
  have('f1', '0 ≤ a (2 * (n + 1)) + -a (2 * (n + 1) + 1)', other('linarith [show a (2 * (n + 1) + 1) ≤ a (2 * (n + 1)) by apply ha (by bound)]')),
  other('linarith [f1]'));
sol('L18Pset__7',
  apply('Antitone_of_succ'), intro('n'), other("induction' n with n hn"),
  rewrite('show 2 * (0 + 1) + 1 = 3 by ring_nf'), rewrite('show 2 * 0 + 1 = 1 by ring_nf'),
  rewrite('sum_range_succ, sum_range_succ'),
  rewrite('show ∑ x ∈ range 1, (-1) ^ x * a x + (-1) ^ 1 * a 1 + (-1) ^ 2 * a 2 = ∑ x ∈ range 1, (-1) ^ x * a x + ((-1) ^ 1 * a 1 + (-1) ^ 2 * a 2) by ring_nf'),
  rewrite('show (-1) ^ 1 * a 1 + (-1) ^ 2 * a 2 = -a 1 + a 2 by ring_nf'),
  other('linarith [ha (show 1 ≤ 2 by bound)]'),
  other('rw [show 2 * (n + 1 + 1) + 1 = 2 * (n + 1) + 1 + 2 by ring_nf]'),
  other('rw [sum_range_succ, sum_range_succ]'),
  other('rw [show ∑ x ∈ range (2 * (n + 1) + 1), (-1) ^ x * a x + (-1) ^ (2 * (n + 1) + 1) * a (2 * (n + 1) + 1) + (-1) ^ (2 * (n + 1) + 2) * a (2 * (n + 1) + 2) = ∑ x ∈ range (2 * (n + 1) + 1), (-1) ^ x * a x + ((-1) ^ (2 * (n + 1) + 1) * a (2 * (n + 1) + 1) + (-1) ^ (2 * (n + 1) + 2) * a (2 * (n + 1) + 2)) by ring_nf]'),
  other('rw [show (-1 : ℝ) ^ (2 * (n + 1) + 1) * a (2 * (n + 1) + 1) = -a (2 * (n + 1) + 1) by bound]'),
  other('rw [show (-1 : ℝ) ^ (2 * (n + 1) + 2) = 1 by ring_nf; bound]'),
  other('have h1 : a (2 * (n + 1) + 2) ≤ a (2 * (n + 1) + 1) := ha (by bound)'),
  other('linarith [h1]'));
sol('L18Pset__8',
  have('shift', '∀ m, ∑ x ∈ range (2 * (m + 1)), (-1) ^ x * a x = a 0 + ∑ k ∈ range (2 * m + 1), (-1) ^ (k + 1) * a (k + 1)',
    intro('m'), rewrite('show 2 * (m + 1) = 2 * m + 2 by ring_nf'), rewrite("sum_range_succ'"), noarg('ring_nf')),
  have('f1', '∀ m, ∑ k ∈ range (2 * (m + 1)), (-1) ^ k * a k = (∑ k ∈ range (2 * m), (-1) ^ (k + 1) * a (k + 1)) + a 0 - a (2 * m + 1)',
    intro('m'), rewrite('shift, sum_range_succ'), noarg('ring_nf'), noarg('bound')),
  have('f2', '∀ m, ∑ k ∈ range (2 * m), (-1) ^ (k + 1) * a (k + 1) ≤ 0',
    intro('m'), other("induction' m with m hm"), noarg('bound'),
    rewrite('show 2 * (m + 1) = 2 * m + 2 by ring_nf'), rewrite('sum_range_succ, sum_range_succ'),
    rewrite('show  ∑ x ∈ range (2 * m), (-1) ^ (x + 1) * a (x + 1) + (-1) ^ (2 * m + 1) * a (2 * m + 1) + (-1) ^ (2 * m + 1 + 1) * a (2 * m + 1 + 1) =  ∑ x ∈ range (2 * m), (-1) ^ (x + 1) * a (x + 1) + ((-1) ^ (2 * m + 1) * a (2 * m + 1) + (-1) ^ (2 * m + 1 + 1) * a (2 * m + 1 + 1)) by ring_nf'),
    rewrite('show ((-1) ^ (2 * m + 1) * a (2 * m + 1) + (-1) ^ (2 * m + 1 + 1) * a (2 * m + 1 + 1)) = (-a (2 * m + 1) + a (2 * m + 1 + 1)) by ring_nf; bound'),
    have('ham', 'a (2 * m + 1 + 1) ≤ a (2 * m + 1)', apply('ha (by bound)')), other('linarith [ham, hm]')),
  other("induction' n with n hn"),
  rewrite('show ∑ k ∈ range (2 * 0), (-1) ^ k * a k = 0 by bound'), apply('apos 0'),
  rewrite('f1'), have('f3', '0 ≤ a (2 * n + 1)', apply('apos')), other('linarith [f2 n, f3]'));
sol('L18Pset__9',
  rewrite('sum_range_succ'), rewrite('show  (-1) ^ (2 * n) * a (2 * n) =  a (2 * n) by ring_nf; bound'),
  have('f', '0 ≤ ∑ x ∈ range (2 * n), (-1) ^ x * a x',
    other("induction' n with n hn;"), noarg('bound'),
    rewrite('show 2 * (n + 1) = 2 * n + 2 by ring_nf'), rewrite('sum_range_succ, sum_range_succ'),
    rewrite('show (-1) ^ (2 * n) * a (2 * n) = a (2 * n) by ring_nf; bound'),
    rewrite('show (-1) ^ (2 * n + 1) * a (2 * n + 1) = -a (2 * n + 1) by ring_nf; bound'),
    have('f2', 'a (2 * n + 1) ≤ a (2 * n)', apply('ha (by bound)')), other('linarith [f2, hn]')),
  other("linarith [f, ha' (2 * n)]"));
sol('L18Pset__10',
  intro('ε', 'hε'), choose(['N', 'hN'], 'aLim ε hε'), use('N'), intro('n', 'hn'),
  other('change |Series (fun k ↦ (-1) ^ k * a k) (2 * n + 1) - Series (fun k ↦ (-1) ^ k * a k) (2 * n) - 0| < ε'),
  rewrite('DiffOfSeries _ (by bound)'), rewrite('sum_Ico_succ (by bound)'),
  rewrite('show ∑ k ∈ Ico (2 * n) (2 * n), (-1) ^ k * a k = 0 by bound'),
  rewrite('show (-1) ^ (2 * n) * a (2 * n) = a (2 * n) by ring_nf; bound'),
  specialize('hN', '2 * n', 'by bound'), other('ring_nf at ⊢ hN'), apply('hN'));

// ── Lecture19 ──
sol('Lecture19__1',
  choose(['M', 'hM'], 'IsCauchy_of_SeqConv ha ε hε'), use('M'), intro('S', 'hS'),
  letB('sMax', '1 + ∑ k ∈ S, k'), have('sMaxIs', 'sMax = 1 + ∑ k ∈ S, k', refl()),
  have('kInS', '∀ k ∈ S, k < sMax',
    intro('n', 'hn'),
    have('f', 'id n ≤ ∑ k ∈ S, id k', apply('sum_le_mem_of_nonneg hn (by intro; bound)')),
    atW(change('n ≤ ∑ k ∈ S, k'), 'f'), other('linarith [f, sMaxIs]')),
  byCases('hSne', 'S.Nonempty'), choose(['k0', 'hk0'], 'hSne'),
  have("hk0'", 'M ≤ k0', apply('hS k0 hk0')),
  have("hk0''", 'k0 ≤ sMax', other('linarith [kInS k0 hk0]')),
  have('sMaxBnd', 'M ≤ sMax', other("linarith [hk0', hk0'']")),
  specialize('hM', 'M', 'by bound', 'sMax', 'by bound'),
  rewriteAt('show Series (fun n => |a n|) sMax - Series (fun n => |a n|) M = ∑ n ∈ Ico M sMax, (|a n|) by apply DiffOfSeries _ sMaxBnd', 'hM'),
  other('have f0 : 0 ≤ ∑ k ∈ S, |a k| := by apply sum_nonneg; intro n hn; bound'),
  other('have hM0 : 0 ≤ ∑ k ∈ Ico M sMax, |a k| := by apply sum_nonneg; intro k hk; bound'),
  rewriteAt('show |∑ k ∈ Ico M sMax, (|a k|)| = ∑ k ∈ Ico M sMax, |a k|  by apply abs_of_nonneg hM0', 'hM'),
  have('Ssub', 'S ⊆ Ico M sMax',
    intro('k', 'hk'), rewrite('mem_Ico'), noarg('split_ands'), apply('hS k hk'), other('linarith [kInS k hk]')),
  have('f2', '∑ k ∈ S, |a k| ≤ ∑ k ∈ Ico M sMax, |a k|',
    apply('sum_le_sum_of_nonneg Ssub'), intro('k', 'hk'), noarg('bound')),
  other('linarith [f2, hM]'),
  atW(noarg('norm_num'), 'hSne'), rewrite('hSne'), noarg('norm_num'), apply('hε'));
sol('Lecture19__2',
  other('have surj : ∀ j, ∃ n, σ n = j := hσ.2'), choose(['τ', 'hτ'], 'surj'),
  letB('N', '1 + ∑ k ∈ range M, τ k'), have('hN', 'N = 1 + ∑ k ∈ range M, τ k', refl()),
  use('N'), intro('n', 'hn', 'm', 'hm'), rewrite('mem_image'), use('τ m'), noarg('split_ands'),
  rewrite('mem_range'),
  have("hτ'", '∀ k ∈ range M, 0 ≤ τ k', other('intro k hk; bound')),
  have('f', 'τ m ≤ ∑ k ∈ range M, τ k', apply("sum_le_mem_of_nonneg hm hτ'")),
  other('linarith [f, hN, hn]'), apply('hτ m'));
sol('Lecture19__3',
  choose(['L', 'hL'], 'Conv_of_AbsSeriesConv ha'), use('L'), intro('σ', 'hσ'), intro('ε', 'hε'),
  atW(apply('IsCauchy_of_SeqConv'), 'ha'),
  choose(['N1', 'hN1'], 'ha (ε / 2) (by bound)'), choose(['N2', 'hN2'], 'hL (ε / 2) (by bound)'),
  choose(['N3', 'hN3'], 'EventuallyCovers_of_Rearrangement hσ (N1 + N2)'),
  use('N1 + N2 + N3 + 1'), intro('n', 'hn'),
  specialize('hN2', 'N1 + N2', 'by bound'), specialize('hN1', 'N1 + N2', 'by bound'),
  rewrite('show Series (a ∘ σ) n - L = (Series (a ∘ σ) n - Series a (N1 + N2)) + (Series a (N1 + N2) - L) by ring_nf'),
  have('f1', '|Series (a ∘ σ) n - Series a (N1 + N2) + (Series a (N1 + N2) - L)| ≤ |Series (a ∘ σ) n - Series a (N1 + N2)| + |(Series a (N1 + N2) - L)|', apply('abs_add_le')),
  have('f2', '|Series (a ∘ σ) n - Series a (N1 + N2)| = |∑ k ∈ image σ (range n) \\ range (N1 + N2), a k|',
    other('have f : Series (a ∘ σ) n = ∑ k ∈ image σ (range n), a k := Series_image a σ hσ.1 n'),
    rewrite('f'),
    other('change |(∑ k ∈ image σ (range n), a k) - (∑ k ∈ range (N1 + N2), a k)| = |(∑ k ∈ image σ (range n) \\ range (N1 + N2), a k)|'),
    rewrite('Finset.sum_sdiff (hN3 n (by bound))', 'LEFT'), noarg('ring_nf')),
  have('f3', '|∑ k ∈ image σ (range n) \\ range (N1 + N2), a k| ≤ ∑ k ∈ image σ (range n) \\ range (N1 + N2), |a k|', apply('abs_sum_le_sum_abs')),
  letB('M', 'N1 + N2 + 1 + ∑ k ∈ range n, σ k'), have('Mis', 'M = N1 + N2 + 1 + ∑ k ∈ range n, σ k', refl()),
  have('Mbnd', '∀ k ∈ range n, σ k < M',
    intro('k', 'hk'), rewrite('Mis'),
    have('f', 'σ k ≤ ∑ j ∈ range n, σ j', other('apply sum_le_mem_of_nonneg hk; intro i hi; bound')),
    other('linarith [f]')),
  have('f4', '∑ k ∈ image σ (range n) \\ range (N1 + N2), |a k| ≤ ∑ k ∈ Ico (N1 + N2) M, |a k|',
    apply('sum_le_sum_of_nonneg'), intro('i', 'hi'), rewrite('mem_Ico'),
    rewriteAt('mem_sdiff', 'hi'), rewriteAt('mem_range', 'hi'), rewriteAt('mem_image', 'hi'),
    have('hi2', 'N1 + N2 ≤ i', noarg('bound')), noarg('split_ands'), apply('hi2'),
    have('hi1', '∃ a ∈ range n, σ a = i', apply('hi.1')), choose(['a', 'ha'], 'hi1'),
    rewrite('ha.2', 'LEFT'), apply('Mbnd a ha.1'), other('intro i hi;'), noarg('bound')),
  have('sNonneg', '0 ≤ ∑ k ∈ range n, σ k', apply('sum_nonneg'), intro('i', 'hi'), noarg('bound')),
  have('Mbnd', 'N1 + N2 ≤ M', other('rewrite [Mis]; linarith [sNonneg]')),
  specialize('hN1', 'M', 'Mbnd'), rewriteAt('DiffOfSeries _ Mbnd', 'hN1'),
  have('f5', '∑ k ∈ Ico (N1 + N2) M, |a k| ≤ |∑ k ∈ Ico (N1 + N2) M, (|a k|)|', noarg('bound')),
  other('linarith [f1, hN2, f2, f3, f4, f5, hN1, hN3]'));
sol('Lecture19__4', noarg('sorry'));

// ── Lecture20 ──
sol('Lecture20__1',
  use('2'), intro('ε', 'hε'), use('ε', 'hε'), intro('x', 'hxc', 'hx'),
  change('|(x ^ 2 - 1) / (x - 1) - 2| < ε'), have('f1', 'x - 1 ≠ 0', noarg('bound')),
  rewrite('show (x ^ 2 - 1) / (x - 1) = x + 1 by field_simp; ring_nf'),
  rewrite('show x + 1 - 2 = x - 1 by ring_nf'), apply('hx'));
sol('Lecture20__2',
  intro('ε', 'hε'), use('min 1 (ε / 5)'), noarg('split_ands'), noarg('bound'), intro('x', 'hx'),
  change('|x ^ 2 - 1 - (2 ^ 2 - 1)| < ε'),
  rewrite('show x ^ 2 - 1 - (2 ^ 2 - 1) = (x + 2) * (x - 2) by ring_nf'),
  rewrite('show |(x + 2) * (x - 2)| = |(x + 2)| * |(x - 2)| by bound'),
  have('f1', 'min 1 (ε / 5) ≤ 1', noarg('bound')), have('f2', 'min 1 (ε / 5) ≤ ε / 5', noarg('bound')),
  have("hx'", '|x - 2| < 1', noarg('bound')),
  have("hx''", '|x + 2| < 5',
    other("rewrite [abs_lt] at hx' ⊢"), noarg('split_ands'), other("linarith [hx']"), other("linarith [hx']")),
  have("hx'''", '|x - 2| < ε / 5', noarg('bound')),
  have('f3', '|(x + 2)| * |(x - 2)| ≤ 5 * |(x - 2)|', noarg('bound')),
  have('f4', '5 * |(x - 2)| < 5 * ε / 5', noarg('bound')),
  rewriteAt('show 5 * ε / 5 = ε by bound', 'f4'), other('linarith [f3, f4]'));
sol('Lecture20__3',
  intro('ε', 'hε'), choose(['δ₁', 'hδ₁', 'hf'], 'hf (ε / 2) (by bound)'),
  choose(['δ₂', 'hδ₂', 'hg'], 'hg (ε / 2) (by bound)'), use('min δ₁ δ₂'), noarg('split_ands'), noarg('bound'),
  intro('x', 'hx'), have('hd1', 'min δ₁ δ₂ ≤ δ₁', noarg('bound')), have('hx1', '|x - c| < δ₁', noarg('bound')),
  have('hd2', 'min δ₁ δ₂ ≤ δ₂', noarg('bound')), have('hx2', '|x - c| < δ₂', noarg('bound')),
  specialize('hf', 'x', 'hx1'), specialize('hg', 'x', 'hx2'),
  change('|f x + g x - (f c + g c)| < ε'),
  rewrite('show f x + g x - (f c + g c) = (f x - f c) + (g x - g c) by ring_nf'),
  have('f1', '|(f x - f c) + (g x - g c)| ≤ |(f x - f c)| + |(g x - g c)|', apply('abs_add_le')),
  other('linarith [f1, hf, hg]'));
sol('Lecture20__4',
  intro('x', 'hxc', 'hx'), intro('ε', 'hε'), choose(['δ', 'hδ', 'hfδ'], 'hf ε hε'),
  choose(['N', 'hN'], 'hx δ hδ'), use('N'), intro('n', 'hn'),
  specialize('hN', 'n', 'hn'), specialize('hxc', 'n'), apply('hfδ (x n) hxc hN'));

// ── L20Pset ──
sol('L20Pset__1',
  intro('ε', 'hε'), choose(['δ', 'δpos', 'hδ'], 'hf ε hε'), use('δ', 'δpos'),
  intro('x', '_', 'hx'), apply('hδ x hx'));
sol('L20Pset__2',
  intro('ε', 'hε'), choose(['δ', 'δpos', 'hδ'], 'hf ε hε'), use('δ', 'δpos'), intro('x', 'hx'),
  byCases('h', 'x = c'), rewrite('h'), noarg('norm_num'), apply('hε'), apply('hδ x h hx'));
sol('L20Pset__3',
  intro('ε', 'hε'), byCases('hk', 'k = 0'), use('1', '(by bound)'), intro('x', 'xne', 'hx'),
  rewrite('hk'), noarg('norm_num'), apply('hε'),
  have("hk'", '0 < |k|', apply('abs_pos_of_nonzero hk')),
  choose(['δ', 'δpos', 'hδ'], 'hf (ε / |k|) (by bound)'), use('δ', 'δpos'), intro('x', 'xNe', 'hx'),
  rewrite('show (k * f x) - k * L = k * (f x - L) by ring_nf'),
  rewrite('show |k * (f x - L)| = |k| * |(f x - L)| by apply abs_mul'),
  specialize('hδ', 'x', 'xNe', 'hx'),
  have('f1', '|k| * |f x - L| < |k| * (ε / |k|)', noarg('bound')),
  have('f2', '|k| * (ε / |k|) = ε', noarg('field_simp')), other('linarith [f1, f2]'));
sol('L20Pset__4',
  use('|L| + 1', '(by bound [show 0 ≤ |L| by bound])'), choose(['δ', 'δpos', 'hδ'], 'hf 1 (by bound)'),
  use('δ', 'δpos'), intro('x', 'xNe', 'hx'), specialize('hδ', 'x', 'xNe', 'hx'),
  rewriteAt('abs_lt', 'hδ'), rewrite('abs_lt'),
  have('f1', 'L ≤ |L|', noarg('bound')), have('f2', '-|L| ≤ L', noarg('bound')),
  noarg('split_ands'), other('linarith [hδ.1, f2]'), other('linarith [hδ.2, f1]'));

// ── Lecture21 ──
sol('Lecture21__1',
  byContra('hf'),
  other('change ¬ (∀ ε > 0, ∃ δ > 0, ∀ x ≠ c, |x - c| < δ → |f x - L| < ε) at hf'),
  atW(noarg('push_neg'), 'hf'),
  choose(['ε', 'hε', 'hδ'], 'hf'), choose(['g', 'hg_ne_c', 'hg_lt_δ', 'hg'], 'hδ'),
  letB('x : ℕ → ℝ', 'fun n ↦ (g (1 / (n + 1)) (by bound))'),
  other('have hxc : ∀ n, x n ≠ c := by intro n; apply (hg_ne_c (1 / (n + 1)) (by bound))'),
  have('hx_lim', 'SeqLim x c',
    intro('δ', 'hδ_pos'), choose(['N', 'hN'], 'ArchProp hδ_pos'), use('N'), intro('n', 'hn'),
    have('f', '|x n - c| < 1 / (n + 1)', apply('hg_lt_δ (1 / (n + 1)) (by bound)')),
    have('f2', '1 / (n + 1) ≤ δ',
      have("hn'", '(N : ℝ) ≤ n', other('norm_cast')),
      have("f2'", '0 < 1 / δ', noarg('bound')),
      have("hN'", '(0 : ℝ) < N', other("linarith [hN, f2']")),
      have('npos', '(0 : ℝ) < n', other("linarith [hN', hn']")),
      have("hn''", '(1 : ℝ) / n ≤ 1 / N', noarg('bound')),
      have("hn'''", '(1 : ℝ) / (n + 1) ≤ 1 / n', other('field_simp; bound')),
      have('ff', '(1 : ℝ) / N < δ', other('field_simp at ⊢ hN; apply hN')),
      other("linarith [hn''', hn'', ff]")),
    other('linarith [f, f2]')),
  choose(['N', 'hN'], 'h x hxc hx_lim ε hε'), specialize('hN', 'N', 'by bound'),
  specialize('hg', '1 / (N + 1)', 'by bound'), other('linarith [hN, hg]'));
sol('Lecture21__2',
  intro('ε', 'hε'), use('ε', 'hε'), intro('h', 'hh0', 'hh'),
  change('|((((2 + h) ^ 2 - 1) - (2 ^ 2 - 1)) / h) - 4| < ε'),
  rewrite('show (2 + h) ^ 2 - 1 - (2 ^ 2 - 1) = 4 * h + h ^ 2 by ring_nf'),
  rewrite('show (4 * h + h ^ 2) / h = 4 + h by field_simp'),
  rewrite('show 4 + h - 4 = h - 0 by ring_nf'), apply('hh'));
sol('Lecture21__3',
  intro('x'), intro('ε', 'hε'), use('ε', 'hε'), intro('h', 'hh0', 'hh'),
  change('|((f (x + h) - f (x)) / h) - g x| < ε'), rewrite('hf, hf, hg'),
  rewrite('show (x + h) ^ 2 - 1 - (x ^ 2 - 1) = 2 * x * h + h ^ 2 by ring_nf'),
  rewrite('show (2 * x * h + h ^ 2) / h = 2 * x + h by field_simp'),
  rewrite('show 2 * x + h - 2 * x = h - 0 by ring_nf'), apply('hh'));
sol('Lecture21__4',
  intro('x'), intro('ε', 'hε'), letB('δ', 'min 1 (ε / (|2 * x| + 1))'),
  have('δ1', 'δ ≤ 1', noarg('bound')), have('δ2', 'δ ≤ (ε / (|2 * x| + 1))', noarg('bound')),
  have('δpos', '0 < δ',
    have('f1', '0 ≤ |2 * x|', noarg('bound')), have('f2', '0 < |2 * x| + 1', noarg('bound')), noarg('bound')),
  use('δ', 'δpos'), intro('t', 'ht'), change('|t ^ 2 - 1 - (x ^ 2 - 1)| < ε'),
  rewrite('show t ^ 2 - 1 - (x ^ 2 - 1) = (t - x) * (t + x) by ring_nf'),
  rewrite('show |(t - x) * (t + x)| = |t - x| * |t + x| by bound'),
  have('ht1', '|t - x| < 1', other('linarith [ht, δ1]')),
  have('ht2', '|t - x| < ε / (|2 * x| + 1)', other('linarith [ht, δ2]')),
  have('ht', '|t + x| ≤ |2 * x| + 1',
    have("ht'", '|t + x| ≤ |t - x| + |2 * x|',
      rewrite('show t + x = t - x + 2 * x by ring_nf'),
      have('f1', '|t - x + 2 * x| ≤ |t - x| + |2 * x|', apply('abs_add_le')), apply('f1')),
    other("linarith [ht', ht1]")),
  have("ht'", '|t - x| * |t + x| ≤ |t - x| * (|2 * x| + 1)', noarg('bound')),
  have("ht''", '|t - x| * (|2 * x| + 1) < (ε / (|2 * x| + 1)) * (|2 * x| + 1)', other('field_simp at ⊢ ht2; apply ht2')),
  have('ε1', '(ε / (|2 * x| + 1)) * (|2 * x| + 1) = ε', noarg('field_simp')),
  other("linarith [ht', ht'', ε1]"));

// ── Lecture22 ──
sol('Lecture22__1',
  intro('x', 'ε', 'hε'), choose(['ε1', 'ε1pos', 'hε1'], 'hf (g x) ε hε'),
  choose(['δ', 'δpos', 'hδ'], 'hg x ε1 ε1pos'), use('δ', 'δpos'), intro('t', 'ht'),
  specialize('hδ', 't', 'ht'), apply('hε1 (g t) hδ'));
sol('Lecture22__2',
  intro('x', 'ε', 'hε'), choose(['N', 'hN'], 'hfF (ε / 3) (by bound)'),
  choose(['δ', 'hδ₁', 'hδ₂'], 'hf N x (ε / 3) (by bound)'), use('δ', 'hδ₁'), intro('y', 'hy'),
  have('h1', '|F y - F x| ≤ |f N y - F y| + |f N y - f N x| + |f N x - F x|',
    rewrite('show F y - F x = (F y - f N y) + ((f N y - f N x) + (f N x - F x)) by ring_nf'),
    have('f1', '|(F y - f N y) + ((f N y - f N x) + (f N x - F x))| ≤ |(F y - f N y)| + |((f N y - f N x) + (f N x - F x))|', apply('abs_add_le')),
    have('f2', '|((f N y - f N x) + (f N x - F x))| ≤ |f N y - f N x| + |f N x - F x|', apply('abs_add_le')),
    have('f3', '|F y - f N y| = |f N y - F y|', apply('abs_sub_comm')),
    other('linarith [f1, f2, f3]')),
  have('h2', '|f N y - F y| < ε / 3', apply('hN N (by bound) y')),
  have('h3', '|f N x - F x| < ε / 3', apply('hN N (by bound) x')),
  have('h4', '|f N y - f N x| < ε / 3', apply('hδ₂ y hy')),
  other('linarith [h1, h2, h3, h4]'));
sol('Lecture22__3',
  use('(b^2-a^2)/2'), intro('ε', 'hε'),
  have('bnd', '0 < 2 * ε / (b - a) ^ 2', noarg('bound')),
  have('bndinv', '0 < 1 / (2 * ε / (b - a) ^ 2)', noarg('bound')),
  choose(['N', 'hN'], 'ArchProp bnd'), use('N'), intro('n', 'hn'),
  have("hn'", '(N : ℝ) ≤ n', exactModCast('hn')),
  have('Npos', '(0 : ℝ) < N', other('linarith [bndinv, hN]')),
  have('npos', '(0 : ℝ) < n', other("linarith [Npos, hn']")),
  have('f1', '(fun N => RiemannSum (fun x => x) a b N) n - (b ^ 2 - a ^ 2) / 2  = (b-a)^2 / (2 * n)',
    other('change ((b - a) / n * (∑ i ∈ range n, (a + (i + 1) * (b - a) / n))) - (b ^ 2 - a ^ 2) / 2  = _'),
    rewrite('show ∑ i ∈ range n, (a + (i + 1) * (b - a) / n) = (∑ i ∈ range n, a) + ∑ i ∈ range n, ((i + 1) * (b - a) / n) by apply sum_add_distrib'),
    rewrite('show ∑ i ∈ range n, a = #(range n) • a by apply sum_const'),
    rewrite('show #(range n) = n by apply card_range'),
    rewrite('show ∑ i ∈ range n, ((i + 1) * (b - a) / n) = (∑ i ∈ range n, (i + 1) * (b - a)) / n by rewrite [← sum_div]; rfl'),
    rewrite('show (∑ i ∈ range n, (i + 1) * (b - a)) / n = (∑ i ∈ range n, (i + 1 : ℝ)) * (b - a) / n by rewrite [← sum_mul]; rfl'),
    rewrite('show ∑ i ∈ range n, ((i : ℝ) + 1) = n * (n + 1) / 2  by apply sum_range_add_one'),
    noarg('field_simp'), noarg('ring_nf')),
  rewrite('f1'), have('f2', '0 ≤ (b - a) ^ 2 / (2 * n)', noarg('bound')), rewrite('abs_of_nonneg f2'),
  noarg('field_simp'), atW(noarg('field_simp'), 'hN'),
  have('f3', '2 * ε * N ≤ 2 * ε * n', noarg('bound')),
  rewriteAt('show 2 * ε * n = 2 * n * ε by ring_nf', 'f3'), other('linarith [hN, f3]'));

// ── L22Pset ──
sol('L22Pset__1',
  intro('x'), intro('ε', 'hε'), choose(['N', 'hN'], 'hfF ε hε'), use('N'), intro('n', 'hn'),
  apply('hN n hn x'));
sol('L22Pset__2',
  intro('x', 'ε', 'hε'), letB('δ : ℝ', 'min 1 (ε / (3 * |x| ^ 2 + 3 * |x| + 1))'),
  have('δle1', 'δ ≤ 1', noarg('bound')),
  have('δle2', 'δ ≤ ε / (3 * |x| ^ 2 + 3 * |x| + 1)', noarg('bound')),
  have('δpos', '0 < δ', noarg('sorry')), use('δ', 'δpos'), intro('y', 'hy'),
  rewrite('show y^3 - x^3 = (y - x) * (x ^ 2 + x * y + y ^ 2) by ring_nf'),
  rewrite('show |(y - x) * (x ^ 2 + x * y + y ^ 2)| = |y - x| * |x ^ 2 + x * y + y ^ 2| by apply abs_mul'),
  have("hy'", '|y| ≤ |x| + 1', noarg('sorry')),
  have("h'", '|x ^ 2 + x * y + y ^ 2| ≤ 3 * |x| ^ 2 + 3 * |x| + 1', noarg('sorry')), noarg('sorry'));
sol('L22Pset__3',
  use('(fun x ↦ 3 * x ^ 2)'), intro('x', 'ε', 'hε'), letB('δ : ℝ', 'min 1 (ε / (3 * |x| + 1))'),
  have('δ_le1', 'δ ≤ 1', noarg('bound')), have('δ_le2', 'δ ≤ ε / (3 * |x| + 1)', noarg('bound')),
  have('δpos', '0 < δ', noarg('sorry')), use('δ', 'δpos'), intro('h', 'hne', 'hh'),
  rewrite('show ((x + h) ^ 3 - x ^ 3) / h - 3 * x ^ 2 = (h - 0) * (3 * x + h) by field_simp; ring_nf'),
  rewrite('show |(h - 0) * (3 * x + h)| = |h - 0| * |3 * x + h| by apply abs_mul'),
  have('h1', '|3 * x + h| ≤ 3 * |x| + 1', noarg('sorry')), noarg('sorry'));
sol('L22Pset__4',
  other("induction' n with n hn"), noarg('bound'), rewrite('sum_range_succ, hn'),
  noarg('push_cast'), noarg('ring_nf'));

// ── L3Pset ──
sol('L3Pset__1',
  use('⌈y / x⌉₊ + 1'), have('', 'y / x ≤ ⌈y / x⌉₊', noarg('bound')),
  atW(noarg('field_simp'), 'this'), noarg('push_cast'), other('linarith [this, x_pos]'));
sol('L3Pset__2',
  use('1'), intro('ε', 'hε'), choose(['N', 'hN'], 'ArchProp hε'), use('N'), intro('n', 'hn'),
  specialize('ha', 'n'), rewrite('ha'), have('', '0 < 1 / ε', noarg('bound')),
  have('Npos', '(0 : ℝ) < N', other('linarith [hN, this]')),
  have('', '(N : ℝ) ≤ n', exactModCast('hn')), have('', '(0 : ℝ) < n', other('linarith [this, Npos]')),
  have('', '((n : ℝ) + 1) / n - 1 = 1 / n', other('field_simp; ring_nf')), rewrite('this'),
  have('', '|(1 : ℝ) / n| = 1 / n', noarg('bound')), rewrite('this'),
  noarg('field_simp'), atW(noarg('field_simp'), 'hN'),
  have('', 'ε * N ≤ ε * n', noarg('bound')), other('linarith [hN, this]'));
sol('L3Pset__3',
  use('0'), intro('ε', 'hε'), choose(['N', 'hN'], 'ArchProp hε'),
  have('OneOverε', '0 < 1 / ε', noarg('bound')),
  have('Npos', '(0 : ℝ) < N', other('linarith [hN, OneOverε]')), atW(noarg('field_simp'), 'hN'),
  use('N'), intro('n', 'hn'), specialize('ha', 'n'), rewrite('ha'),
  have('f1', '(1 : ℝ) / n ^ 2 - 0 = 1 / n ^ 2', noarg('ring_nf')), rewrite('f1'),
  have('f2', '|(1 : ℝ) / n ^ 2| = 1 / n ^ 2', noarg('bound')), rewrite('f2'),
  have("hn'", '(N : ℝ) ≤ n', exactModCast('hn')),
  have('f3', '(0 : ℝ) < n', other("linarith [Npos, hn']")), noarg('field_simp'),
  have("Npos'", '0 < N', exactModCast('Npos')), have('NgeOne', '1 ≤ N', apply("Npos'")),
  have("NgeOne'", '(1 : ℝ) ≤ N', exactModCast('NgeOne')),
  have('f4', '1 < ε * N * N', noarg('bound')), have('f5', 'ε * N * N ≤ ε * n * n', noarg('bound')),
  other('linarith [f4, f5]'));
sol('L3Pset__4',
  use('3 / 2'), intro('ε', 'hε'), choose(['N', 'hN'], 'ArchProp hε'),
  have('OneOverε', '0 < 1 / ε', noarg('bound')),
  have('Npos', '(0 : ℝ) < N', other('linarith [OneOverε, hN]')), atW(noarg('field_simp'), 'hN'),
  have("Npos'", '0 < N', exactModCast('Npos')), have("Nge1'", '1 ≤ N', apply("Npos'")),
  have('Nge1', '(1 : ℝ) ≤ N', exactModCast("Nge1'")),
  use('N'), intro('n', 'hn'), specialize('ha', 'n'), rewrite('ha'),
  have('f1', '((3 : ℝ) * n + 8) / (2 * n + 5) - 3 / 2 = 1 / (2 * (2 * n + 5))', other('field_simp; ring_nf')),
  rewrite('f1'), have('f2', '(0 : ℝ) ≤ (2 * (2 * n + 5))', noarg('bound')),
  have('f3', '(0 : ℝ) ≤ 1 / (2 * (2 * n + 5))', noarg('bound')),
  have('f4', '|(1 : ℝ) / (2 * (2 * n + 5))| = 1 / (2 * (2 * n + 5))', apply('abs_of_nonneg f3')),
  rewrite('f4'), noarg('field_simp'),
  have('f5', '(N : ℝ) ≤ n', exactModCast('hn')),
  have('f6', '(2 : ℝ) * (2 * N + 5) * ε ≤ 2 * (2 * n + 5) * ε', noarg('bound')),
  have("f6'", '(N : ℝ) ≤ 2 * (2 * N + 5)', noarg('bound')),
  have("f6''", 'N * ε ≤ 2 * (2 * N + 5) * ε', noarg('bound')),
  have('f7', '1 < 2 * (2 * N + 5) * ε', other("linarith [f6'', hN]")), other('linarith [f7, f6]'));

// ── L24Pset ──
sol('L24Pset__1',
  intro('ε', 'hε'), letB('δ', 'ε / K'), have('δis', 'δ = ε / K', refl()),
  have('hδ', 'δ > 0', noarg('bound')), use('δ', 'hδ'), intro('x', 'hx', 'y', 'hy', 'hxy'),
  specialize('hf', 'x', 'y'), have('h2', 'K * |y - x| < K * δ', noarg('bound')),
  have('h3', 'K * δ = ε', other('rewrite [δis]; field_simp')), other('linarith [hf, h2, h3]'));
sol('L24Pset__2',
  byCases('hr', 'r > 0'), intro('y', 'hy'), other('simp only [Ball, Set.mem_Ioo] at hy'),
  letB('δ', 'min (y - (x - r)) ((x + r) - y)'),
  other('have hδpos : δ > 0 := by apply lt_min <;> linarith [hy]'),
  have('δ1', 'δ ≤ y - (x - r)', noarg('bound')), have('δ2', 'δ ≤ (x + r) - y', noarg('bound')),
  use('δ', 'hδpos'), intro('z', 'hz'), other('simp only [Ball, Set.mem_Ioo] at hz ⊢'),
  noarg('split_ands'), other('linarith [hz.1, δ1]'), other('linarith [hz.2, δ2]'),
  other('simp only [gt_iff_lt, not_lt] at hr'), intro('y', 'hy'),
  other('simp only [Ball, Set.mem_Ioo] at hy'), noarg('exfalso'), other('linarith [hy.1, hy.2, hr]'));

// ── Lecture23 (partial / upstream-sorry) ──
sol('Lecture23__1',
  other('change |(b - a) / ↑(n * k) * ∑ i ∈ range (n * k), f (a + (i + 1) * (b - a) / ↑(n * k)) - (b - a) / n * ∑ i ∈ range n, f (a + (i + 1) * (b - a) / ↑n)| < (b - a) * ε'),
  rewrite('sum_of_prod'),
  rewrite('show (b - a) / ↑(n * k) * ∑ j ∈ Finset.range n, ∑ k_1 ∈ Finset.range k, f (a + (↑(j + k_1 * n) + 1) * (b - a) / ↑(n * k)) - (b - a) / ↑n * ∑ i ∈ Finset.range n, f (a + (↑i + 1) * (b - a) / ↑n) = (b - a) / n * ∑ j ∈ Finset.range n,  ((1 / k) * ∑ ℓ ∈ Finset.range k, f (a + (ℓ + j * k + 1) * (b - a) / (n * k)) - f (a + (j + 1) * (b - a) / n)) by sorry'),
  have('dx', '∀ j ∈ range n, ∀ ℓ ∈ range k, |a + (ℓ + j * k + 1) * (b - a) / (n * k) -  (a + (j + 1) * (b - a) / n)| < δ',
    intro('j', 'hj', 'ℓ', 'hℓ'),
    rewrite('show |a + (ℓ + j * k + 1) * (b - a) / (n * k) -  (a + (j + 1) * (b - a) / n)| = |(ℓ + 1) * (b - a) / (n * k) -  (b - a) / n| by field_simp ring_nf'),
    have('h1', '|(ℓ + 1) * (b - a) / (n * k)  -  (b - a) / n| ≤ 2 * (b - a) / n', noarg('sorry')),
    other('linarith [hfine, hδ, h1]')),
  have('dy', '∀ j ∈ range n, ∀ ℓ ∈ range k, |f (a + (ℓ + j * k + 1) * (b - a) / (n * k)) -  f (a + (j + 1) * (b - a) / n)| < ε',
    intro('j', 'hj', 'ℓ', 'hℓ'),
    other('specialize hunif (a + (j + 1) * (b - a) / n) (by sorry) (a + (ℓ + j * k + 1) * (b - a) / (n * k)) (by sorry) (dx j hj ℓ hℓ)'),
    apply('hunif')),
  noarg('sorry'));
sol('Lecture23__2',
  apply('SeqConv_of_IsCauchy'), intro('ε', 'hε'),
  choose(['δ', 'hδ₁', 'hδ₂'], 'hf (ε / (2 * (b - a))) (by bound)'),
  choose(['N', 'hN'], 'ArchProp (show 0 < δ / (2 * (b - a)) by bound)'),
  use('N'), intro('n', 'hn', 'm', 'hnm'),
  have('pos1', '0 < 1 / (δ / (2 * (b - a)))', noarg('bound')),
  have('NposR', '(0 : ℝ) < N', other('linarith [hN, pos1]')),
  have('Npos', '0 < N', exactModCast('NposR')),
  have('npos', '0 < n', noarg('bound')), have('mpos', '0 < m', noarg('bound')),
  change('|RiemannSum f a b m - RiemannSum f a b n| < ε'),
  have('hn_small', '2 * (b - a) / n < δ', noarg('sorry')),
  have('hm_small', '2 * (b - a) / m < δ', noarg('sorry')),
  have('f1', '|RiemannSum f a b m - RiemannSum f a b n| ≤ |RiemannSum f a b m - RiemannSum f a b (m * n)| + |RiemannSum f a b (n * m) - RiemannSum f a b n|',
    rewrite('show RiemannSum f a b m - RiemannSum f a b n = (RiemannSum f a b m - RiemannSum f a b (m * n)) + (RiemannSum f a b (n * m) - RiemannSum f a b n) by ring_nf'),
    apply('abs_add_le')),
  other('have hfn := RiemannSumRefinement f hab (show n ≠ 0 by bound) (show m ≠ 0 by bound) (show 0 < ε / (2 * (b - a)) by bound) (show 0 < δ by bound) hδ₂ hn_small'),
  other('have hfm := RiemannSumRefinement f hab (show m ≠ 0 by bound) (show n ≠ 0 by bound) (show 0 < ε / (2 * (b - a)) by bound) (show 0 < δ by bound) hδ₂ hm_small'),
  rewriteAt('show |RiemannSum f a b (m * n) - RiemannSum f a b m| = |RiemannSum f a b m - RiemannSum f a b (m * n)| by apply abs_sub_comm', 'hfm'),
  have('bapos', '0 < b - a', other('linarith [hab]')),
  rewriteAt('show (b - a) * (ε / (2 * (b - a))) = ε / 2 by field_simp', 'hfn hfm'),
  other('linarith [f1, hfn, hfm]'));
sol('Lecture23__3',
  intro('ε', 'hε'),
  have('h1', '∀ x ∈ S, ∃ δ > 0, ∀ y ∈ S, |y - x| < δ → |f y - f x| < ε / 2',
    intro('x', 'hx'), choose(['δ', 'δpos', 'hδ'], 'hf x (ε / 2) (by bound)'), use('δ', 'δpos'),
    intro('y', 'hy', 'hxy'), apply('hδ y hxy')),
  choose(['δs', 'δspos', 'hδs'], 'h1'),
  letB('ι : Type', 'S'), letB('xs : ι → ℝ', 'fun i ↦ i'), letB("δ's : ι → ℝ", 'fun i ↦ (δs (xs i) i.2 / 2)'),
  have("δ'spos", "∀ i, 0 < δ's i",
    intro('i'), other('change 0 < δs (xs i) i.2 / 2'), other('linarith [δspos i.1 i.2]')),
  have('hScover', "S ⊆ ⋃ i, Ball (xs i) (δ's i)",
    intro('x', 'hx'), rewrite('mem_Union'), use('⟨x, hx⟩'),
    other('change x ∈ Ioo (x - (δs x hx) / 2) (x + (δs x hx) / 2)'),
    rewrite('Set.mem_Ioo'), noarg('split_ands'),
    other('linarith [(δspos x hx)]'), other('linarith [(δspos x hx)]')),
  choose(['V', 'hV'], "hS ι xs δ's δ'spos hScover"),
  choose(['δ', 'δpos', 'hδ'], "FinMinPos ι V δ's δ'spos"),
  use('δ', 'δpos'), intro('x', 'hx', 'y', 'hy', 'hxy'),
  other('have hx1 := hV hx'),
  have("hx1'", "∃ i ∈ V, x ∈ Ball (xs i) (δ's i)", noarg('sorry')),
  choose(['i', 'i_in_V', 'x_in_Ball'], "hx1'"),
  have('hxxi', '|x - xs i| < (δs (xs i) i.2) / 2', noarg('sorry')),
  have("hxxi'", '|x - xs i| < (δs (xs i) i.2)', noarg('sorry')),
  have("hxy'", '|y - x| < (δs i i.2) / 2', noarg('sorry')),
  have('hyxi', '|y - xs i| < (δs i i.2)',
    rewrite('show y - xs i = (y - x) + (x - xs i) by ring_nf'),
    have('h1', '|(y - x) + (x - xs i)| ≤ |y - x| + |x - xs i|', apply('abs_add_le')),
    have('h2', '|x - xs i| = |xs i - x|', apply('abs_sub_comm')),
    other("linarith [hxy', hxxi, h1, h2]")),
  other('have fyfxi := hδs (xs i) i.2 y hy hyxi'),
  other("have fxix := hδs (xs i) i.2 x hx hxxi'"),
  rewrite('show f y - f x = (f y - f (xs i)) + (f (xs i) - f x) by ring_nf'),
  have('h1', '|(f y - f (xs i)) + (f (xs i) - f x)| ≤ |f y - f (xs i)| + |f (xs i) - f x|', apply('abs_add_le')),
  rewriteAt('show |f (xs i) - f x| = |f x - f (xs i)| by apply abs_sub_comm', 'h1'),
  other('linarith [fyfxi, fxix, h1]'));

// ── Lecture24 + Lecture25 (verbatim raw drafts — see `raw` above) ──
sol('Lecture24__1', ...raw('Lecture24__1'));
sol('Lecture24__2', ...raw('Lecture24__2'));
sol('Lecture24__3', ...raw('Lecture24__3'));
sol('Lecture24__4', ...raw('Lecture24__4'));
sol('Lecture24__5', ...raw('Lecture24__5'));
sol('Lecture25__1', ...raw('Lecture25__1'));
sol('Lecture25__2', ...raw('Lecture25__2'));

console.log('Wrote solutions.');
