function checkJSixteenSource(input,U) {
 const observations=[],norm=s=>s.replace(/\s+/g,""),get=r=>input.pool[input.roles[r]].body;
 const s=get("source"),a=get("audit"),p=JSON.parse(get("projection")),first=JSON.parse(get("first")),recovery=JSON.parse(get("recovery_result"));
 const note=(label,fn)=>{try{const ok=fn();observations.push({label,pass:ok===true,detail:ok===true?"PASS":String(ok)});}catch(e){observations.push({label,pass:false,detail:String(e)});}};
 const decl=(body,name)=>{const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=re.exec(body);if(!m)throw Error("Missing declaration "+name);const tail=body.slice(m.index+m[0].length);const end=/\n(?:private )?theorem |\n#print axioms |\nend P196\./.exec(tail);return body.slice(m.index,m.index+m[0].length+(end?end.index:tail.length)).trim();};
 const word=w=>"["+w.join(",")+"]",key=w=>w.join(",");
 const tree=[...s.matchAll(/RankTree\.node\s+(\d+)\s+\[([0-9,\s]+)\]\s+(\d+)/g)].map(m=>({pivot:Number(m[1]),word:m[2].split(",").map(x=>Number(x.trim())),rank:Number(m[3])}));
 const rows=[...s.matchAll(/private theorem new_fast_row_(\d{3}) :\s*checkRow rankTree SevenColumn\.fastPrefixPredecessors \[([0-9,]+)\] (\d+) = true := by\s*decide \+kernel/g)].map(m=>({name:"new_fast_row_"+m[1],word:m[2].split(",").map(Number),rank:Number(m[3])}));
 note("Immutable whole bodies and first selection",()=>{
  for(const [sha,v] of Object.entries(input.pool)){const id=U.rawIdentity(U.utf8Encode(v.body,33554432));U.assertIdentity(id,v.record,sha);if(id.computed_git_blob!==sha)throw Error("Pool-key mismatch");}
  return input.pool[input.roles.source].record.computed_git_blob==="66297128d478d14e4332fa841448d4ee71394183"&&input.pool[input.roles.audit].record.computed_git_blob==="b62fd79be7d8d2c0bc6c7ee3c96788d8c9367fc0"&&first.source_body===s&&first.audit_body===a&&JSON.stringify(first.roots)===JSON.stringify(p.roots);
 });
 note("Exactly the saved57 nodes and16 roots",()=>{
  const expected=new Map(p.nodes.map(x=>[key(x.word),x.rank]));
  const rootsDef="def finiteJRoots : List Word := ["+p.roots.map(x=>word(x.word)).join(",")+"]";
  return tree.length===57&&expected.size===57&&new Set(tree.map(x=>key(x.word))).size===57&&tree.every(x=>expected.get(key(x.word))===x.rank&&x.pivot===x.word.reduce((v,d)=>19*v+d,1))&&p.roots.length===16&&norm(s).includes(norm(rootsDef))&&JSON.stringify(input.expected.roots)===JSON.stringify(p.roots);
 });
 note("Only57 new complete-fast row obligations and exact All references",()=>{
  const expected=new Map(tree.map(x=>[key(x.word),x.rank]));
  const refs=[...decl(s,"checked_fast_rows").matchAll(/new_fast_row_\d{3}/g)].map(x=>x[0]);
  return rows.length===57&&new Set(rows.map(x=>key(x.word))).size===57&&rows.every(x=>expected.get(key(x.word))===x.rank)&&refs.length===57&&new Set(refs).size===57&&rows.every(x=>refs.includes(x.name))&&/^import P196\.Direct196Nongrowth\.EarlierFiveAncestryCuts\nimport P196\.Agent104P620Witness\.FastInverse\n/.test(s)&&(s.match(/^import /gm)||[]).length===2;
 });
 note("Existing completeness bridge is reused literally",()=>{
  return decl(s,"checked_rows")===decl(get("H_proof_pattern_source"),"checked_rows")&&get("fast_inverse").includes("s ∈ fastPrefixPredecessors p ↔ s ∈ prefixPredecessors p")&&norm(decl(s,"checked_rows")).includes("(SevenColumn.fastPrefixPredecessors_mem_iff(p:=p)(s:=q)).mprh")&&norm(get("prefix_certificate")).includes("theoremcheckedRows_of_complete_enumeration{tree:RankTree}{predfast:Word→ListWord}(checked:CheckedRowstreefast)(complete:∀pq,q∈predp→q∈fastp):CheckedRowstreepred")&&norm(get("prefix_certificate")).includes("|.node_prleftright=>left.AllP∧Ppr∧right.AllP");
 });
 note("New short-width evidence and exact root rank bounds",()=>{
  const widths=decl(s,"checked_widths"),lookup=decl(s,"lookup_sixteen_roots");
  const exactLookup=p.roots.map(x=>"lookup rankTree "+word(x.word)+" = some "+x.rank).join(" ∧ ");
  return recovery.first_attempt==="UNKNOWN"&&recovery.failed_short_width.length===0&&recovery.short_width_inspection.length===57&&Object.values(recovery.overlap).every(x=>x.length===0)&&norm(widths).includes("rankTree.All(funw_r=>w.length=5∧P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w=true)".replace(/\s+/g,""))&&(widths.match(/\(by decide \+kernel\)/g)||[]).length===57&&norm(decl(s,"checked_initials")).includes("finiteJRoots.all(checkInitialrankTree4)=true:=bydecide+kernel")&&norm(lookup).includes(norm(exactLookup))&&norm(a).includes(norm("example : "+exactLookup+" := lookup_sixteen_roots"));
 });
 note("Full8 SAME canonical age endpoint and two-Nat contradiction",()=>{
  const d=decl(s,"numeric_after_five_no_sixteen_j_roots");
  const type="(n t : Nat) (hn : 0 < n) (ht : 5 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) : ¬ (wordPrefix (columnSum d L) 5 ∈ finiteJRoots)";
  return norm(d).includes(norm("theorem numeric_after_five_no_sixteen_j_roots "+type+" := by"))&&norm(d).includes("P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rankrankTreechecked_rowschecked_widthsn hntdLrhdhLhr".replace(/\s+/g,""))&&norm(d).includes("obtain⟨r,hr,hr4⟩:=checkInitial_soundhc")&&norm(d).includes("exactrank_age_conflicttrhthr4htime")&&!d.includes("omega")&&norm(s).includes("privatetheoremrank_age_conflict(tr:Nat)(ht:5≤t)(hr:r≤4)(htr:t≤r):False:=byomega")&&norm(a).includes(norm("example "+type+" := by exact numeric_after_five_no_sixteen_j_roots n t hn ht d L hd hL"))&&get("earlier_five").includes("theorem numeric_time_le_rank (tree : RankTree)");
 });
 note("Every public theorem has its complete imported audit",()=>{
  const names=[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
  const expected=["checked_fast_rows","checked_rows","checked_widths","checked_initials","lookup_sixteen_roots","numeric_after_five_no_sixteen_j_roots"];
  const simple=[
    "example : CheckedRows rankTree SevenColumn.fastPrefixPredecessors := checked_fast_rows",
    "example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows",
    "example : rankTree.All (fun w _r => w.length = 5 ∧ P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) := checked_widths",
    "example : finiteJRoots.all (checkInitial rankTree 4) = true := checked_initials"
  ];
  return JSON.stringify(names)===JSON.stringify(expected)&&simple.every(x=>norm(a).includes(norm(x)))&&expected.every(x=>s.includes("#print axioms "+x)&&a.includes("#print axioms "+x))&&(a.match(/^example\b/gm)||[]).length===6&&(s.match(/^private theorem /gm)||[]).length===58&&!/^\s*(?:axiom|sorry|admit)\b/m.test(s)&&!s.includes("by_contra");
 });
 note("Whole text inverse and truthful reset/recovery history",()=>{
  const inv=JSON.parse(get("inverse")),history=JSON.parse(get("history")),construction=JSON.parse(get("construction"));
  for(const st of inv.stages){const before=inv.bodies[st.before.computed_git_blob].body,after=inv.bodies[st.after.computed_git_blob].body;const x=st.span;if(before.slice(x.start,x.start+x.deleted.length)!==x.deleted)throw Error("Deleted span mismatch");if(before.slice(0,x.start)+x.inserted+before.slice(x.start+x.deleted.length)!==after)throw Error("Forward creation mismatch");if(after.slice(0,x.start)+x.deleted+after.slice(x.start+x.inserted.length)!==before)throw Error("Reverse creation mismatch");}
  return inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.counts.whole_bodies===3&&construction.driver_invocations===1&&history.preparation.some(x=>x.outcome==="UNKNOWN_AFTER_RUNTIME_REPLACEMENT")&&input.history.original_literal_inspection==="UNKNOWN_AFTER_RUNTIME_RESET"&&input.history.source_author_comparison_runs_before_intent===0&&input.history.source_changes_after_first===0&&input.history.kernel_runs===0&&input.history.native_runs===0&&input.history.rank_propagation===0;
 });
 return{schema:"p196-J-sixteen-author-source-checks-v1",scope:input.scope,observations,total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),qualification:"One static new-source comparison only. No Lean/kernel, inverse enumeration, rank propagation, model, native or accepted-row/source replay."};
}