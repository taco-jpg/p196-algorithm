function checkPhase36Cut(I, H) {
 const checks = [];
 const add = (name, pass, detail) => checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const equal = (a,b) => JSON.stringify(a)===JSON.stringify(b);
 const d=I.selected, full=I.original;
 add("selected schema",d.schema==="p196-phase36-fifteen-zero-one-extension-saved-subgraph-v1");
 add("saved-edge-only selection",d.transition_evaluations===0);
 add("all nineteen eighth coefficients",equal(d.stages[0].states,Array.from({length:19},(_,i)=>[13,17,3,1,13,15,0,i])));
 add("only phases36 through45",equal(d.stages.map(s=>s.phase),Array.from({length:10},(_,i)=>36+i)));
 add("306 selected rows",d.total_states===306);
 add("442 selected edges",d.total_edges===442);
 for(let a=0;a<d.stages.length;a++){
  const s=d.stages[a], f=full.stages.find(x=>x.phase===s.phase);
  add("phase"+s.phase+" literal source definition",I.finite.includes("def at"+s.phase+" : List (List Nat) :=\n  "+JSON.stringify(s.states)));
  add("phase"+s.phase+" distinct ordered source indices",equal(s.source_indices,[...new Set(s.source_indices)].sort((x,y)=>x-y)));
  for(let i=0;i<s.states.length;i++)
   add("phase"+s.phase+" row"+i+" original identity",equal(s.states[i],f.states[s.source_indices[i]]));
  if(a){
   const p=d.stages[a-1], prev=new Set(p.source_indices);
   const originalEdges=f.edges.filter(e=>prev.has(e[0]));
   const pm=new Map(p.source_indices.map((v,i)=>[v,i]));
   const nm=new Map(s.source_indices.map((v,i)=>[v,i]));
   add("phase"+s.phase+" complete saved-edge restriction",equal(s.edges,originalEdges.map(e=>[pm.get(e[0]),e[1],nm.get(e[2])])));
   for(let i=0;i<s.edges.length;i++){
    const e=s.edges[i];
    add("phase"+s.phase+" edge"+i+" index bounds",e[0]>=0&&e[0]<p.states.length&&(e[1]===0||e[1]===1)&&e[2]>=0&&e[2]<s.states.length);
   }
   if(s.phase<45)for(let i=0;i<p.states.length;i++)for(let c=0;c<2;c++)
    add("phase"+(s.phase-1)+" row"+i+" carry"+c+" unfiltered edge",s.edges.filter(e=>e[0]===i&&e[1]===c).length===1);
  }
 }
 for(let s=36;s<44;s++){
  const p=d.stages.find(x=>x.phase===s),n=d.stages.find(x=>x.phase===s+1),k=p.states[0].length,r=n.states[0].length;
  add("finite step"+s+" complete two-bit quantifier",I.finite.includes("theorem step"+s+" : ∀ c : Fin 2,\n    at"+s+".all (fun q => decide (forwardPrefix "+s+" q c.val "+r+" ∈ at"+(s+1)+")) = true"));
  add("actual step"+s+" same-row API",I.actual.includes("caps_forward_mem width rows hc b hb\n    "+s+" (by decide) "+k+" (by decide) (by omega) "+r+" (by decide) at"+s+" at"+(s+1)+" hm"+s+" step"+s));
 }
 for(let i=0;i<d.stages[9].states.length;i++)
  add("terminal row"+i+" official-cut prefix",equal(d.stages[9].states[i].slice(0,4),[4,5,10,9]));
 add("terminal45 source heads are4or9",I.terminal45.every(q=>q[0]===4||q[0]===9));
 add("terminal45 retained97 rows",I.terminal45.length===97);
 add("one actual terminal guard",I.actual.includes("have terminal45 := profile 45 (by decide) (by decide)")&&I.actual.includes("44 (by decide) 6 (by decide) (by omega) at44 at45"));
 add("same-row bounded actual eighth",I.actual.includes("bounded.1 d (by rw [h8]; simp)")&&I.actual.includes("exact seed_cover ⟨d, by omega⟩"));
 add("tail used to derive width8",I.actual.includes("caps_scalar_tail width rows hc (b+36) ht")&&I.actual.includes("(0 : Nat) ≠ scalar (b+36)")&&I.actual.includes("have hw7 : 7 ≤ width"));
 add("tail scalar definition exact",I.scalar.includes("([8,16,14,10,2,4] : List Nat).getD (t % 6) 0"));
 add("official TenNine reused",I.actual.includes("exact Terminal45TenNineCut.caps_phase45_ten_nine_impossible width rows hc b hb h45"));
 const decls=I.identities.modules.flatMap(m=>m.declarations);
 add("all23 full declarations",decls.length===23);
 for(const x of decls){
  add("full declaration "+x.name,H.pin(x.full).git_blob===x.full_pin.git_blob);
  add("complete type "+x.name,H.pin(x.type).git_blob===x.type_pin.git_blob);
  if(x.body!==null)add("complete body "+x.name,H.pin(x.body).git_blob===x.body_pin.git_blob);
 }
 for(const m of I.identities.modules){
  const src=m.module.endsWith("Finite")?I.finite:I.actual;
  add(m.module+" all complete declaration bodies present",m.declarations.every(x=>src.includes(x.full)));
 }
 const main=decls.find(x=>x.name==="caps_phase36_thirteen_fifteen_zero_impossible");
 add("generic original-cap statement",main.type.includes("(hc : capsB width rows = true)")&&main.type.includes("(hb : b = 0 ∨ b = 80 ∨ b = 160)")&&main.type.includes("take 7 = [13,17,3,1,13,15,0]")&&main.type.endsWith(": False"));
 add("no added width or historical hypotheses",!/\bhw|\bh27|\bh20|N12/.test(main.type));
 add("no sorry/admit/axiom/native_decide",!/\b(sorry|admit|axiom|native_decide)\b/.test(I.actual+I.finite));
 add("exact11+2 printed declarations",(I.finite.match(/^#print axioms /gm)||[]).length===11&&(I.actual.match(/^#print axioms /gm)||[]).length===2);
 add("source preparation inverse",I.actual.replace(I.delta.regions[0].after,I.delta.regions[0].before)===I.oldActual);
 add("generator preparation inverse",I.generator.replace(I.delta.regions[1].after,I.delta.regions[1].before)===I.oldGenerator);
 for(const x of I.api.entries){
  add("API "+x.source_file+"."+x.name+" full identity",H.pin(x.full).git_blob===x.full_pin.git_blob);
  add("API "+x.source_file+"."+x.name+" full type",H.pin(x.type).git_blob===x.type_pin.git_blob);
 }
 add("all14 called API entries",I.api.entries.length===14);
 return {schema:"p196-phase36-thirteen-fifteen-zero-author-checks-v1",status:checks.every(x=>x.pass)?"PASS_STATIC_SOURCE_AND_SAVED_DATA_ONLY":"FAIL",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),model_transition_evaluations:0,Lean_invocations:0,old_payload_reads:0};
}
