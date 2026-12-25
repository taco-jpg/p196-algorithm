module.exports = (function (input) {
  const { source, audit, rows, oldSource, foundation, module } = input;
  const checks = [];
  const test = (name, ok, detail = "") => checks.push({ name, passed: !!ok, detail });
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const numbers = a => a.map(r => Array.isArray(r) ? numbers(r) : Number(r));
  const matrix = name => {
    const re = new RegExp("private def " + name + " \\(w : Nat\\) : List Nat :=\\n  \\((\\[.*?\\]) : List \\(List Nat\\)\\)\\.getD w \\[\\]", "s");
    const hit = source.match(re); test("private table present: " + name, !!hit);
    return hit ? JSON.parse(hit[1]) : [];
  };
  const expected = {
    values: rows.map(r => r.vals.map(Number)), widths: rows.map(r => r.widths),
    clocks: rows.map(r => r.clocks),
    outerHeads: rows.map(r => r.heads.slice(0,9).map(h => h[0])),
    secondHeads: rows.map(r => r.heads.slice(0,9).map(h => h[1]))
  };
  const tables = {};
  for (const name of Object.keys(expected)) {
    tables[name] = matrix(name); test("literal matrix matches original data: " + name, same(tables[name], expected[name]));
  }
  const seedMatch = source.match(/private def seed \(w : Nat\) : Nat :=\n  \((\[[^\n]+\]) : List Nat\)\.getD w 0/);
  const seeds = seedMatch ? JSON.parse(seedMatch[1]) : [];
  test("three exact seeds", same(seeds, rows.map(r => Number(r.seed))));
  const reverse = n => BigInt(n.toString().split("").reverse().join(""));
  const initialRows = [...source.matchAll(/^  \| ([0-2]), ([0-2]) => (\[[^\n]*\])$/gm)]
    .map(m => ({ w:Number(m[1]), t:Number(m[2]), d:JSON.parse(m[3]) }));
  test("exactly nine new digit rows", initialRows.length === 9);
  const base = [196n]; for (let t = 0; t < 7; t++) base.push(base[t] + reverse(base[t]));
  test("initial196 phase values", same(base.slice(5).map(String), ["52514","94039","187088"]));
  const oldTable = name => {
    const pos = oldSource.indexOf("private def " + name + " : Nat → List Nat");
    const last = oldSource.indexOf("\nprivate ", pos+1);
    const body = oldSource.slice(pos,last<0?undefined:last);
    const m = body.match(/^\s*\| 1 => (\[[^\n]*\])$/m);
    test("original000 table found: " + name, !!m);
    return m ? JSON.parse(m[1]) : [];
  };
  const old = {};
  for (const n of Object.keys(expected)) old[n] = oldTable(n);
  for (const r of rows) {
    let n = BigInt(r.seed);
    for (let t = 0; t < 3; t++) {
      const d = initialRows.find(x => x.w===r.w && x.t===t)?.d;
      test(`boundary ${r.w}/${t}: actual integer`, n === BigInt(r.vals[t]));
      test(`boundary ${r.w}/${t}: exact canonical digits`, !!d && same(d,n.toString().split("").reverse().map(Number)));
      test(`boundary ${r.w}/${t}: width and bounds`, !!d && d.length===r.widths[t] && d.length<=9 && d.every(x=>Number.isInteger(x)&&x>=0&&x<=9) && d[d.length-1]>0);
      const q = d ? d.map((x,i)=>x+d[d.length-1-i]) : [];
      let carry=0;for(const qv of q) carry=Math.floor((qv+carry)/10);
      test(`boundary ${r.w}/${t}: actual terminal carry`, carry===r.clocks[t]);
      test(`boundary ${r.w}/${t}: all three saved heads`, same(q.slice(0,3),r.heads[t]));
      test(`boundary ${r.w}/${t}: divisibility and nonzero3`, n%11n===0n&&n%3n!==0n);
      test(`boundary ${r.w}/${t}: nonpalindrome`, n!==reverse(n));
      test(`boundary ${r.w}/${t}: modulo99 phase5`, n%99n===base[t+5]%99n);
      n+=reverse(n);
    }
    test(`control ${r.w}: actual third-step merge`, n===189928981n && n===BigInt(old.values[1]));
    test(`control ${r.w}: positive and distinct from196`, BigInt(r.seed)>0n && BigInt(r.seed)!==196n);
    test(`control ${r.w}: initial modulo99`, BigInt(r.seed)%99n===44n);
    for(let t=3;t<13;t++){
      test(`tail ${r.w}/${t}: imported integer only`, tables.values[r.w]?.[t]===old.values[t-2]);
      test(`tail ${r.w}/${t}: imported width only`, tables.widths[r.w]?.[t]===old.widths[t-2]);
    }
    for(let t=3;t<12;t++)test(`tail ${r.w}/${t}: imported carry entry only`,tables.clocks[r.w]?.[t]===old.clocks[t-2]);
    for(let t=3;t<9;t++)test(`tail ${r.w}/${t}: imported head pair only`,tables.outerHeads[r.w]?.[t]===old.outerHeads[t-2]&&tables.secondHeads[r.w]?.[t]===old.secondHeads[t-2]);
  }
  test("full first-hit final value from old table",old.values[10]===87508680578);
  test("source imports only existing ordinary control",same([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Actual196NongrowthAdjacency.OuterElevenNineHundredControls"]));
  test("audit imports exact new module",same([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]));
  const names = ["three_deeper000_controls","three_deeper000_all_time_mod99_shadow"];
  test("exactly two public theorem declarations",same([...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),names));
  const auditTypes=[...audit.matchAll(/^example([\s\S]*?) :=\n/gm)].map(m=>m[1]);
  test("exactly two complete imported examples",auditTypes.length===2);
  names.forEach((n,i)=>{
    const m=source.match(new RegExp("^theorem "+n+"([\\s\\S]*?) := by\\n","m"));
    test("full imported type exact: "+n,!!m&&m[1]===auditTypes[i]);
  });
  const prints=names.map(n=>module+"."+n);
  test("source has exactly two fully qualified axiom queries",same([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),prints));
  test("audit has exactly two fully qualified axiom queries",same([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),prints));
  test("namespace closes exactly",source.endsWith("end "+module+"\n"));
  test("no proof gaps, axioms, native tactics or commands",!/\b(sorry|admit|native_decide|run_tac)\b|^\s*(axiom|axioms)\s/m.test(source));
  test("bounded elaboration options",source.includes("set_option maxHeartbeats 4000000")&&!source.includes("set_option maxHeartbeats 0"));
  test("original control consumed by exact name",source.includes("OuterElevenNineHundredControls.prior000_then100_control"));
  test("original shadow consumed by exact name",source.includes("OuterElevenNineHundredControls.prior000_all_time_mod99_shadow (t - 2)"));
  test("initial finite trajectory horizon exactly three",source.includes("∀ w : Fin 3, ∀ t : Fin 3,\n      orbit (seed w.val) t.val = initialState w.val t.val"));
  test("only new merge transition evaluated",source.includes("∀ w : Fin 3, step (initialState w.val 2) = 189928981"));
  test("bounded canonical coverage Fin9",source.includes("∀ w : Fin 3, ∀ t : Fin 3, ∀ i : Fin 9")&&source.includes("Nat.lt_of_lt_of_le hi hh.2.1"));
  test("old merge projected from original table",source.includes("have h := hv (⟨1, by decide⟩ : Fin 11)")&&source.includes("change orbit 189860000 1 = 189928981 at h"));
  test("unbounded tail has correct starting guard",source.includes("private theorem tail_alignment (w : Fin 3) (t : Nat) (ht : 3 ≤ t)")&&source.includes("orbit (seed w.val) t = orbit 189860000 (t - 2)"));
  test("new and old index equalities retained",source.includes("3 + (t - 3) = t")&&source.includes("1 + (t - 3) = t - 2"));
  test("orbit_add used at exact new/old joins",source.includes("LychrelCertificates.orbit_add (seed w.val) 3 (t - 3)")&&source.includes("LychrelCertificates.orbit_add 189860000 1 (t - 3)"));
  test("same supplied digit rows retained",source.includes("fun t => if t < 3 then initialDigits w.val t else D (t - 2)"));
  test("same supplied widths retained",source.includes("fun t => if t < 3 then initialWidth w.val t else K (t - 2)"));
  test("all finite horizon fields retained",["∀ t : Fin 13","∀ t : Fin 12","∀ t : Fin 9","t < 13","t < 12"].every(s=>audit.includes(s)));
  test("canonical and arithmetic tail use original fields",source.includes("hcan (t - 2) (by omega)")&&source.includes("exact ha (t - 2) (by omega)"));
  test("carry and heads use original fields",source.includes("(hc ⟨t.val - 2, by omega⟩)")&&source.includes("hh (⟨t.val - 2, by omega⟩ : Fin 7)"));
  test("palindrome and first-hit use original fields",source.includes("rw [tail_alignment w 12 (by decide)]\n    exact hp")&&source.includes("exact hn (t - 2) (by omega)"));
  test("shadow index is phase5",source.includes("(t - 2) + 7 = t + 5")&&audit.includes("orbit 196 (t + 5) % 99"));
  test("no Temporal induction or CRT duplication",!/\binduction\b|\bCRT\b|orbit_mod99_pow_of_dvd11/.test(source));
  const literalNames=["tail_value_tables","tail_width_tables","tail_clock_tables","tail_head_tables"];
  for(const n of literalNames){
    const p=source.indexOf("private theorem "+n);
    const end=source.indexOf("\nprivate theorem",p+1);
    const block=source.slice(p,end<0?source.length:end);
    test("tail table check has no old arithmetic: "+n,!/\borbit\b|\bstep\b|\bcarry\b|\bPalindrome\b/.test(block));
  }
  test("Foundation orbit_add API exact",foundation.includes("theorem orbit_add (n a b : Nat) :\n    orbit n (a + b) = orbit (orbit n a) b := by"));
  test("Foundation Canonical definition exact",foundation.includes("def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n"));
  test("old public full history endpoint exists",oldSource.includes("theorem prior000_then100_control :"));
  test("old public phase7 endpoint exact",oldSource.includes("theorem prior000_all_time_mod99_shadow (t : Nat) :\n    orbit 189860000 t % 99 = orbit 196 (t + 7) % 99"));
  return {status:checks.every(c=>c.passed)?"STATIC_SOURCE_ARITHMETIC_PASS_NATIVE_PENDING":"STATIC_CHECK_FAILED",checks:checks.length,passed:checks.filter(c=>c.passed).length,failed:checks.filter(c=>!c.passed),details:checks,arithmetic_scope:"Only three new initial states per seed, each new merge step, and original196 times5..7; old-tail entries are compared with original public data, not reevaluated.",new_native_stages:0};
});
