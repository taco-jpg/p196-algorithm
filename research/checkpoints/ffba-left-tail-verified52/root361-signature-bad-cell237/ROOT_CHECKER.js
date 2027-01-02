function reviewBadCell(I,A,H){
 const rows=[],q=(name,v)=>{rows.push({name,passed:!!v});if(!v)throw Error(name);},eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 q("fixed source",I.source.identity.git_blob==="93c25b48129af28753f3f57034b49a53bf5c02bc"&&eq(H(I.source.text),I.source.identity));
 q("fixed driver",I.driver.identity.git_blob==="ab53d2c24fdeb7229affc8a4d031733874dadd35"&&eq(H(I.driver.text),I.driver.identity));
 const bad=I.complete_project_owners.find(o=>o.module==="P196.OriginalCountObserver.HistoryTenBadSingleton"),base=I.complete_project_owners.find(o=>o.module==="P196.OriginalCountObserver.FixedDepthTwoBase");
 const table=s=>{const k=s.indexOf("private def safeRows"),start=s.indexOf("[",s.indexOf(":=",k));return JSON.parse(s.slice(start,s.indexOf("\n]",start)+2));};
 const T=table(bad.text);q("complete523x19 original table",T.length===523&&T.every(r=>r.length===19&&r.every(t=>Number.isInteger(t)&&t>=0&&t<523)));
 q("accepted projection uses identical table",JSON.stringify(T)===JSON.stringify(table(base.text)));
 const pred=Array.from({length:523},()=>[]);for(let s=0;s<523;s++)for(let x=0;x<19;x++)pred[T[s][x]].push([s,x]);
 const reached=new Set([23]),todo=[23];for(let i=0;i<todo.length;i++)for(const[s]of pred[todo[i]])if(!reached.has(s)){reached.add(s);todo.push(s);}
 const G=I.finite_certificate.states;q("full backward region is exactly39 states",reached.size===39&&JSON.stringify([...reached].sort((a,b)=>a-b))===JSON.stringify(G));
 let incoming=0,high=0,external=0;for(let s=0;s<523;s++)for(let x=0;x<19;x++)if(reached.has(T[s][x])){incoming++;if(x>9)high++;if(!reached.has(s))external++;}
 q("every original incoming edge retains region and small coefficient",incoming>0&&high===0&&external===0);
 const coverage=Array(523).fill(0);for(let b=0;b<17;b++)for(let i=0;i<32;i++)coverage[(32*b+i)%523]++;
 q("17 blocks cover all523 states with21 duplicates",coverage.every(n=>n>0)&&coverage.reduce((s,n)=>s+n,0)===544&&coverage.filter(n=>n===2).length===21);
 const cap=[8,8,1,3,2,0,0,0,2,3,1,8,8];q("literal family cap enters23",cap.reduce((s,x)=>T[s][x],0)===23);q("zero suffix remains23",T[23][0]===23);
 const source=I.source.text,driver=I.driver.text;
 q("all four source statement headers literal",A.full_types.filter(c=>c.kind==="theorem").every(c=>source.includes(c.header+" := by")));
 q("outside predicate all k same word",source.includes("def outsideFamilyCells (v : Word) : Prop :=\n  ∀ k : Nat, fullRawSignature v ≠ fullRawSignature (family k)"));
 const expected=[
 "∀ (k : Nat) (v : Word), Ready v →\n      observation fullBase v = observation fullBase (family k) →\n      BadWord (width v) (columns v)",
 "∀ (k : Nat) (v : Word), Ready v →\n      fullRawSignature v = fullRawSignature (family k) →\n      BadWord (width v) (columns v)",
 "∀ k : Nat, ∃ p : Word, ModElevenReady p ∧\n      ¬ BadWord (width p) (columns p) ∧\n      outsideFamilyCells p ∧ stepWord p = family k",
 "¬ (∀ v : Word, Ready v → outsideFamilyCells v →\n      outsideFamilyCells (stepWord v))"];
 const names=["base_observation_family_cell_bad","full_raw_family_cell_bad","family_cell_has_safe_external_predecessor","family_cell_complement_not_forward_closed"];
 names.forEach((n,i)=>q("full imported type "+n,driver.includes("theorem check_"+n+" :\n    "+expected[i]+" :=\n  "+n)));
 q("predicate imported by definitional equality",driver.includes("outsideFamilyCells v ↔\n      ∀ k : Nat, fullRawSignature v ≠ fullRawSignature (family k) := Iff.rfl"));
 q("own FoldedDecimal scope in driver",driver.includes("open DecimalDigits FoldedDecimal\n"));
 q("private names only existing lookup",source.includes("let _ ← Lean.getConstInfo nm")&&source.includes("OpenDecl.explicit id.getId nm")&&!/addDecl|addAndCompile|mkAxiom|axiom\s/.test(source));
 q("source proofs are kernel terms",!/\bsorry\b|\badmit\b|\bnative_decide\b|#eval|#reduce/.test(source)&&source.match(/decide \+kernel/g).length===20);
 q("Ready bound supplied to original all-input induction",source.includes("(ready_pair_bound v hv) hg").valueOf()&&source.includes("have hx : x ≤ 18 := hxs x List.mem_cons_self"));
 q("true center survives base projection",source.includes("have hc : v.center = (family k).center := congrArg Prod.snd hb"));
 q("same predecessor all-cell exclusion",source.includes("obtain ⟨p, hp, hn, he, _⟩ := family_safe_five k")&&source.includes("exact hn (full_raw_family_cell_bad j p hp.1 hj)"));
 q("nonclosure uses original same-word step",source.includes("have hs := h p hp.1 hout")&&source.includes("exact hs 0 (congrArg fullRawSignature he)"));
 const audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);q("4+4 exact final audits",JSON.stringify(audits(source))===JSON.stringify(names)&&JSON.stringify(audits(driver))===JSON.stringify(names.map(n=>"P196.OriginalCountObserver.QuietGapSignatureBadCellAudit.check_"+n)));
 return {schema:"P196_BAD_CELL_ROOT_DISTINCT_CHECKS_V1",passed:rows.length,failed:0,rows,finite:{unique_edges:523*19,region_states:39,incoming_edges:incoming,high_incoming:high,external_incoming:external,block_instances:544*19,duplicated_states:21},scope:"Exact source, all physical finite edges and full driver contracts; native qualification remains pending."};
}