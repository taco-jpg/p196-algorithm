// Static list/type/source checks only; no Lean, native, artifact, or ref operations.
function checkSurvivor32(input,hashText){
 const checks=[],check=(name,pass,evidence={})=>checks.push({name,pass:!!pass,evidence});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const tuples=t=>[...t.matchAll(/\((\d+), (\d+), (\d+), (\d+)\)/g)].map(x=>x.slice(1).map(Number));
 const old=tuples(input.oldLiteral),next=tuples(input.newLiteral),src=input.source,audit=input.audit,full=input.fullType;
 const oldPin=hashText(input.oldSource),auditPin=hashText(input.oldAudit);
 check("genuine a202 source pin retained",oldPin.bytes===8208&&oldPin.sha256==="c068fe18ad23e960ff253eae101f1700fce530ec2d57394f748626e00ec3e6b7"&&oldPin.git_blob_sha1==="d4ef046b5a00acc79969c4663a4d72e2f095b44f");
 check("genuine a202 audit pin retained",auditPin.bytes===3657&&auditPin.sha256==="2a994d8726ccd285e4fda313c4c06693e693ce30a2b1e70ce8cfe54d152df47c"&&auditPin.git_blob_sha1==="11b16170fbffc3a7df0c246935caa792c757b446");
 check("exact old34 literal occurs in old source and expanded audit",input.oldSource.split(input.oldLiteral).length===3&&input.oldAudit.split(input.oldLiteral).length===2);
 check("old list exactly34 unique four-coordinate tuples",old.length===34&&new Set(old.map(JSON.stringify)).size===34&&old.every(t=>t.length===4));
 check("new list exactly32 unique four-coordinate tuples",next.length===32&&new Set(next.map(JSON.stringify)).size===32&&next.every(t=>t.length===4));
 const filtered=old.filter(([a,b])=>a!==2||b===9);
 check("new ordered literal equals only the requested predicate filter",eq(next,filtered));
 const removed=old.filter(([a,b])=>a===2&&b!==9);
 check("exactly the two requested tuples removed",eq(removed,[[2,0,9,9],[2,0,9,14]]));
 check("literal two-line deletion is the entire list-text delta",input.deletionLines.reduce((s,line)=>s.replace(line,""),input.oldLiteral)===input.newLiteral);
 check("all remaining coordinates and order retained",eq(next,old.slice(2)));
 check("first-coordinate groups remain3 plus12 plus17",eq([2,4,9].map(a=>next.filter(t=>t[0]===a).length),[3,12,17]));
 check("no project imports in raw finite module",eq([...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["Std"]));
 check("audit imports exactly the new module",eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[input.cfg.module]));
 check("public namespace and full endpoint are exact",src.includes("namespace "+input.cfg.module+"\n")&&src.endsWith("end "+input.cfg.module+"\n"));
 check("exactly one public theorem",eq([...src.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),["candidate34_filter32"]));
 check("private definitions only hold the two exact lists",src.includes("private def candidates34 : List (Nat × Nat × Nat × Nat) :=\n    "+input.oldLiteral)&&src.includes("private def survivors32 : List (Nat × Nat × Nat × Nat) :=\n    "+input.newLiteral));
 check("private predicate uses precisely first and second coordinates",src.includes("(fun q => decide (q.1 = 2 → q.2.1 = 9)) = survivors32"));
 check("one closed kernel-decide certificate",src.split("decide +kernel").length===2&&src.includes("private theorem filtered_candidates32 :\n    candidates34.filter"));
 check("no admitted or native proof mechanism",!/\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by)\b/.test(src));
 check("no external native checker evaluator or generated result call",!/#eval|extern|Lean\.ofReduceBool|Lean\.reduceBool/.test(src));
 check("no classical context or new axiom declaration",!/\bclassical\b|^axiom\b|^opaque\b/m.test(src));
 check("public binder order and exact only new implication",full.startsWith("    (a b c d : Nat)\n    (h34 : ")&&full.includes("    (hf : a = 2 → b = 9) :")&&[...full.matchAll(/\((?:a b c d|h34|hf) :/g)].length===3);
 check("complete old34 and new32 exposed once each in public type",full.split(input.oldLiteral).length===2&&full.split(input.newLiteral).length===2);
 check("exact source and full expanded audit types match",src.split("theorem candidate34_filter32\n")[1].split(" := by")[0]===full&&audit.split("example\n")[1].split(" := by")[0]===full);
 check("audit applies all six arguments in order",audit.includes("exact "+input.cfg.endpoint+" a b c d h34 hf"));
 check("one complete imported example",audit.match(/^example\b/gm)?.length===1);
 check("qualified source and audit axiom queries match",eq([...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[input.cfg.endpoint])&&eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[input.cfg.endpoint]));
 check("membership proof uses the exact closed equality and direct decision iff",src.includes("change (a, b, c, d) ∈ survivors32\n  rw [← filtered_candidates32]\n  exact List.mem_filter.mpr\n    ⟨h34, decide_eq_true_iff.mpr hf⟩"));
 check("Std-only theorem has no physical assumption or import",!full.includes("Admissible")&&!full.includes("iterPairs")&&!full.includes("Canonical")&&!src.match(/^import P196\./m));
 return{checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,old_count:old.length,new_count:next.length,removed,full_type_pin:hashText(full),native_calls:0,physical_enumerations:0};
}
