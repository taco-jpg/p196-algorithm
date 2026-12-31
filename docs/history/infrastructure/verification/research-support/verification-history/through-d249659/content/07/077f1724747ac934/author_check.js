function check(I,H,R) {
 const checks=[],ck=(name,pass,detail={})=>checks.push({name,pass:!!pass,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s+/g,"");
 const pin=(name,s,p)=>ck(name,H.utf8(s).length===p.bytes&&H.sha256(s)===p.sha256,{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob});
 const imports=s=>[...s.matchAll(/^import (\S+)/gm)].map(m=>m[1]);
 function declaration(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)return null;const rest=s.slice(m.index),end=/\n(?=(?:private )?(?:theorem|def|macro|namespace|end|#print)\b)/.exec(rest);return (end?rest.slice(0,end.index):rest).trimEnd();}
 pin("selected complete source",I.source,I.pins.source);pin("complete full2 audit",I.audit,I.pins.audit);pin("complete dependency plan",I.plan_text,I.pins.plan);
 const P=JSON.parse(I.plan_text),A=JSON.parse(I.original_shared_fifth_plan),B=JSON.parse(I.original56514_plan);
 ck("153 original accepted rows",Object.keys(P.providers).length===153);
 for(const[m,r]of Object.entries(A.providers))ck("literal accepted153 row "+m,eq(P.providers[m],r));
 for(const[m,r]of Object.entries(B.providers))ck("other-parent literal143 row "+m,eq(P.providers[m],r));
 for(const[m,r]of Object.entries(A.pending_providers))ck("literal original pending row "+m,eq(P.pending_providers[m],r));
 for(const[m,r]of Object.entries(A.targets))ck("literal shared-fifth pending target "+m,eq(P.pending_providers[m],r));
 for(const r of B.targets)ck("literal56514 pending target "+r.module,eq(P.pending_providers[r.module],r));
 ck("all13 pending records retained",Object.keys(P.pending_providers).length===13);
 const module=I.contracts.module,target=P.targets[module],all={...P.providers,...P.pending_providers,...P.targets};
 ck("new target exact source/audit",eq(target.source,I.pins.source)&&eq(target.audit,I.pins.audit));
 ck("only selected new imports",eq(imports(I.source),["Lean","P196.Direct196Overflow.BFiveSixFiveNineFifthObstruction","P196.Direct196Overflow.BFiveSixFiveFourteenImpossible"]));
 ck("target imports exact",eq(target.imports,imports(I.source)));
 const seen=new Set(),active=new Set();let edges=0;const errors=[];
 function visit(m){if(seen.has(m))return;if(active.has(m)){errors.push("cycle "+m);return;}const r=all[m];if(!r){errors.push("missing "+m);return;}active.add(m);for(const d of r.imports||[]){if(d.startsWith("P196.")){edges++;visit(d);}else if(!["Lean","Std"].includes(d))errors.push("standard "+d);}active.delete(m);seen.add(m);}
 visit(module);ck("complete minimal acyclic167-node graph",errors.length===0&&seen.size===167&&seen.size===Object.keys(all).length,{errors,nodes:seen.size});
 ck("259 project edges",edges===259&&P.project_import_edges===edges);
 for(const[m,v]of Object.entries(I.accepted_sources)){pin("whole used accepted source "+m,v.source,v.record.source);ck("used accepted source imports "+m,eq(imports(v.source),v.record.imports));ck("accepted record remains literal "+m,eq(v.record,P.providers[m]));}
 for(const api of I.accepted_apis)ck("whole accepted API "+api.name,declaration(I.accepted_sources[api.module].source,api.name)===api.declaration);
 for(const[m,v]of Object.entries(I.pending_sources)){pin("whole pending source "+m,v.source,v.record.source);pin("whole pending audit "+m,v.audit,v.record.audit);ck("pending source imports "+m,eq(imports(v.source),v.record.imports));ck("whole pending record "+m,eq(v.record,P.pending_providers[m]));}
 const publicNames=[...I.source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
 ck("exact full2 public names",eq(publicNames,["previous_ten_twelve_eleven_nine","actual_ten_twelve_eleven_nine_impossible"]));
 ck("exact one public predicate",eq([...I.source.matchAll(/^def (\w+)/gm)].map(m=>m[1]),["TenTwelveElevenNineEarlierAt"]));
 for(const t of I.contracts.theorems){const d=declaration(I.source,t.local_name);ck("complete public header "+t.local_name,d&&d.split(" := by")[0]===t.header);ck("public only original can/head premises "+t.local_name,/\(t n : Nat\) \(d : Nat → Nat\)[\s\S]*\(can : Canonical \(orbit 196 t\) d n\)[\s\S]*\(head : wordPrefix \(columnSum d n\) 4=\[10,12,11,9\]\)/.test(t.header)&&!/\((?:room|clock|width|age)/.test(t.header));ck("source and audit axiom print "+t.name,I.source.includes("#print axioms "+t.name)&&I.audit.includes("#print axioms "+t.name));}
 ck("full predecessor #check",compact(I.audit).includes(compact("#check (@Direct196Overflow.BTenTwelveElevenNineImpossible.previous_ten_twelve_eleven_nine : ∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[10,12,11,9] → Direct196Overflow.BTenTwelveElevenNineImpossible.TenTwelveElevenNineEarlierAt t n d)")));
 ck("full False #check",compact(I.audit).includes(compact("#check (@Direct196Overflow.BTenTwelveElevenNineImpossible.actual_ten_twelve_eleven_nine_impossible : ∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[10,12,11,9] → False)")));
 const def=I.contracts.definition;
 ck("complete predicate declaration",declaration(I.source,def.local_name)===def.full_declaration.trimEnd());
 ck("literal entire predicate rfl audit",I.audit.includes("("+def.rhs+") := rfl"));
 ck("predicate exact function type",compact(I.audit).includes(compact("#check (@"+def.name+" : Nat → Nat → (Nat → Nat) → Prop)")));
 ck("all3 endpoint axiom prints",I.source.match(/^#print axioms/gm).length===3&&I.audit.match(/^#print axioms/gm).length===3&&I.audit.includes("#print axioms "+def.name));
 ck("no admissions or native tactics",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(I.source));
 ck("no bare by_contra or prefix binder",!/\bby_contra\b|(?:have|let|intro)\s+prefix\b/.test(I.source));
 ck("official private aliases",I.source.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)")&&I.source.includes(String.fromCharCode(96)+"P196.Actual196BandP1EscapeRestriction")&&I.source.includes(String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"));
 ck("seven existing private APIs only",eq([...new Set([...I.source.matchAll(/accepted1012119(?:Ten|Escape)\[(\w+)\]/g)].map(m=>m[1]))].sort(),["ten_head_growing_four_frame","growing_emission","ng_cell","ng_old_inverse","ng_zero_one_nine","actual_room_five_of_three","nongrowing_next_cut"].sort()));
 const mode=declaration(I.source,"ten_twelve_eleven_nine_mode");
 ck("legal head10 frame used",mode.includes("12 11 9 q R ad room one head"));
 ck("low1 zero retained",mode.includes("have low1 : carry q 1=0"));
 ck("reverse far1 one retained",mode.includes("have far1 : carry q (R-1)=1")&&mode.includes("have back : 1=(9+carry q (R-1))/10"));
 ck("second modulo bound explicit",mode.includes("12=(q 1+0)%10+(9+1)%10")&&mode.includes("have bounded : (q 1+0)%10<10"));
 ck("no generic G low1one",!mode.includes("carry q 1=1"));
 const ng=declaration(I.source,"nongrowing_ten_twelve_eleven_nine_ports");
 for(const token of ["q R 0 0 0 10","q R 1 0 0 12","q R 2 0 0 11","q R 3 0 1 9"])ck("exact original NG cell "+token,ng.includes(token));
 ck("both neutral9 branches before exclusions",ng.includes("rcases branches with ⟨source3,low4⟩ | ⟨source3,low4⟩")&&ng.includes("refine ⟨0,by decide")&&ng.includes("refine ⟨1,by decide"));
 const pred=declaration(I.source,"previous_ten_twelve_eleven_nine");
 ck("select actual predecessor once",(pred.match(/actual_nongrowing_four_relation/g)||[]).length===1&&!pred.includes("previous_columns"));
 ck("own width derived",pred.includes("actual_room_five_of_three")&&pred.includes("have roomR : 5≤R := by omega"));
 ck("own source clock derived",pred.includes("actual_width_five_three (t-1) R r roomR canR"));
 for(const token of ["Canonical (orbit 196 (t-1)) r R","Admissible R (columnSum r R)","R=n","5≤R","3≤t-1","nextWidth (columnSum r R) R=n","∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i","NoOverflow [10,12,11,9]","k<2","[5,6,5,9+5*k]"])ck("complete retained history "+token,def.rhs.includes(token));
 for(let j=1;j<=4;j++)ck("retained physical cut"+j,def.rhs.includes("actualState R (columnSum r R) "+j+"="));
 ck("low000k far0011 literal",def.rhs.includes("carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1")&&def.rhs.includes("carry (columnSum r R) 4=k ∧ carry (columnSum r R) (R-4)=1"));
 const closing=declaration(I.source,"actual_ten_twelve_eleven_nine_impossible");
 ck("consume complete caller history once",(closing.match(/previous_ten_twelve_eleven_nine t n d can head/g)||[]).length===1);
 ck("split only original k bit",closing.includes("show k=0 ∨ k=1 by omega"));
 ck("both SAME r/R terminal calls",(closing.match(/\(t-1\) R r canR/g)||[]).length===2&&closing.includes("_root_.Direct196Overflow.BFiveSixFiveNineFifthObstruction.actual_five_six_five_nine_impossible")&&closing.includes("_root_.Direct196Overflow.BFiveSixFiveFourteenImpossible.actual_five_six_five_fourteen_impossible"));
 ck("no unrestricted565 or1451 or10459 public claim",publicNames.every(n=>n.includes("ten_twelve_eleven_nine")));
 const scalar=new Function(I.scalar_program)()(I.original_scalar_program);
 ck("original scalar evidence reproduced",eq(scalar,I.scalar_results));
 ck("exact two NG profiles",eq(scalar.complete_immediate_profiles,[{mode:"NG",head:[5,6,5,9],low:[0,0,0,0],far:[0,0,1,1]},{mode:"NG",head:[5,6,5,14],low:[0,0,0,1],far:[0,0,1,1]}]));
 ck("no local growing predecessor",scalar.g_count===0);
 ck("19 legal head10 first-two profiles",scalar.legal_growing_first_two.length===19&&scalar.growing_second_max===9&&scalar.legal_growing_first_two.every(x=>x.low1===0&&x.far1===1&&x.source0===9));
 ck("distinct earlier1451 arm retained",scalar.earlier1451_profiles.some(x=>eq(x.head,[10,3,11,9]))&&scalar.earlier1451_profiles.some(x=>eq(x.head,[10,12,11,9])));
 ck("original10459 source literal",R.files["BTenFourFiveNineReturn.lean"]===I.original10459_source);
 ck("original deeper-history limit literal",R.files["FUTURE_BOUNDARY.md"]===I.original10459_future_boundary&&I.original10459_future_boundary.includes("not formalized as public theorems"));
 let exactSupplierMatches=[];for(const[m,s]of Object.entries(R.provider_sources))if(/(?:theorem|def)\s+\w*ten_twelve_eleven\w*|\[10\s*,\s*12\s*,\s*11\s*,\s*9\]/.test(s))exactSupplierMatches.push(m);
 ck("bounded138-source exact-name/head survey",exactSupplierMatches.length===0,{surveyed:Object.keys(R.provider_sources).length,matches:exactSupplierMatches});
 ck("original138 complete-source archive available",Object.keys(R.provider_sources).length===138);
 ck("coordination uses verified owned comment",I.coordination.owned_comment===8195182063&&I.coordination.root_ledger_untouched===8136809071&&I.coordination.after.whole_readback_exact);
 ck("native and restoration remain0",I.native_actions===0&&P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0&&P.restoration_actions===0);
 const assessments=[
 {topic:"Immediate actual caller",assessment:"The new endpoint closes only1012119. The selected565 condition is derived from its actual predecessor; no unrestricted565 classification is assumed."},
 {topic:"Growing ten-head boundary",assessment:"q0=9 gives low1=0, while the reverse carry forces far1=1. The second output is at most9, so12 is impossible without assuming generic low1one."},
 {topic:"Nongrowing neutral nine",assessment:"The first three existing inverses give565 and ports000/001. The exact fourth0/1 neutral-nine cell retains both9 and14 until same-row exclusions."},
 {topic:"Same witness preservation",assessment:"The accepted actual relation selectsr/R once. Canonical/admissible facts, R=n, every-column map, completeNoOverflow, all eight ports and four actual cuts remain in the public predicate."},
 {topic:"Own guards",assessment:"Current and predecessor width5 and predecessor age3 are derived through existing APIs. Both public entries contain only the canonical row and exacthead4."},
 {topic:"Dependent contradiction",assessment:"The k split invokes pending terminal exclusions at exactly(t-1),R,r. No parent source or original statement is changed or promoted to accepted."},
 {topic:"Earlier scope",assessment:"1451 retains distinct103119. The bounded10459 path is only a locator; no actual occurrence, full10459 history or closure is claimed."},
 {topic:"Qualification",assessment:"All153 accepted records and13 pending records are literal inherited records. Author checks are static/source/scalar observations, not independent review or native acceptance."}
 ];
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196.1012119.author-report.v1",status:failures.length?"AUTHOR_FINDINGS_SOURCE_ONLY":"AUTHOR_PASS_SOURCE_ONLY_NATIVE_PENDING",checks,passed:checks.length-failures.length,failures,assessments,source:I.pins.source,audit:I.pins.audit,plan:I.pins.plan,accepted_providers:153,pending_providers:13,nodes:seen.size,project_edges:edges,full_theorems:2,predicate_bodies:1,native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,object_acquisitions:0,restorations:0};
}
return check;