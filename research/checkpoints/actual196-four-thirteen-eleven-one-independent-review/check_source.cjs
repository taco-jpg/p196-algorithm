function reviewTask51(I,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:pass===true});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const s=I.source,a=I.audit,A=I.api,B=I.author_api,dep=I.dependencies;
 const declarations=text=>[...text.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(m=>({name:m[1],at:m.index}));
 const block=(text,name)=>{const ds=declarations(text),i=ds.findIndex(x=>x.name===name);if(i<0)throw Error("Missing "+name);let end=i+1<ds.length?ds[i+1].at:text.length;const doc=text.indexOf("\n/--",ds[i].at);if(doc>=0&&doc<end)end=doc;const print=text.indexOf("\n#print axioms",ds[i].at);if(print>=0&&print<end)end=print;return text.slice(ds[i].at,end).trim();};
 ck("actual_source_commit",I.actual_source.sha==="3b9575d9e31799e039b7ce290f02600b3c0ccc33");
 ck("actual_author_final",I.actual_final.sha==="e92a7484d126896f8264e672d362eb30193d0e37"&&I.actual_final.tree.sha==="724426727af9ba9130e32d0b929c793c3d81b1c3");
 ck("source_pin",eq(H(s),I.status.source));ck("audit_pin",eq(H(a),I.status.audit));
 for(const r of I.leaves){const h=H(I[r.role]);for(const stage of ["core","final"]){const l=r[stage].leaf;ck(stage+"_actual_"+r.role,l.type==="blob"&&l.mode==="100644"&&l.sha===h.git_blob&&l.size===h.bytes);}}
 ck("two_accepted_imports",eq(s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),dep.imports)&&dep.imports.length===2);
 for(const row of dep.accepted_import_rows)ck("literal_accepted_import_row:"+row.module,eq(row,I.accepted_import_rows.find(x=>x.module===row.module)));
 ck("no_uncompiled_Task50_import",!s.includes("import P196.Actual196NongrowthAdjacency.NineSevenThreeFourIncoming"));
 ck("no_proof_escape",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bnative_decide\b|implemented_by|#eval/.test(s+a));
 ck("twentyone_complete_declarations",declarations(s).length===21);
 ck("twelve_literal_helpers",dep.literal_helpers.count===12&&dep.literal_helpers.names.length===12);
 ck("full_literal_donor_pin",eq(H(I.donor),dep.literal_helpers.source_pin));
 for(const n of dep.literal_helpers.names)ck("literal_helper:"+n,block(s,n)===block(I.donor,n));
 let adapted=block(I.donor,dep.adapted_helper.donor);
 for(const [i,[before,after]]of dep.adapted_helper.frames.entries()){ck("unique_width4_adaptation_"+i,adapted.split(before).length===2);adapted=adapted.replace(before,after);}
 ck("whole_width4_predecessor_adaptation",adapted===block(s,"actual_predecessor_four"));

 const ds=[...s.matchAll(/^theorem (\w+)/gm)].map(m=>{const at=m.index+m[0].length;return{ep:A.module+"."+m[1],raw:s.slice(at,s.indexOf(":= by",at))};});
 const ex=[...a.matchAll(/^example/gm)].map(m=>{const at=m.index+m[0].length;return a.slice(at,a.indexOf(":= by",at));});
 ck("three_public_and_imported_types",ds.length===3&&ex.length===3);
 for(const [i,d]of ds.entries()){
  ck("raw_audit_exact:"+d.ep,d.raw===ex[i]);
  ck("raw_public:"+d.ep,A.raw_public_types[d.ep]===d.raw);
  ck("raw_expanded:"+d.ep,A.raw_expanded_types[d.ep]===ex[i]);
  ck("full_public:"+d.ep,A.full_public_types[d.ep]===d.raw.trim());
  ck("full_expanded:"+d.ep,A.full_expanded_types[d.ep]===ex[i].trim());
  ck("explicit_audit_call:"+d.ep,a.includes("exact "+d.ep+" "+A.argument_order[d.ep].join(" ")));
  ck("source_axiom_endpoint:"+d.ep,s.includes("#print axioms "+d.ep.split(".").at(-1)));
  ck("imported_axiom_endpoint:"+d.ep,a.includes("#print axioms "+d.ep));
 }
 for(const f of ["module","endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","explicit_imported_types"])ck("current_author_API:"+f,eq(A[f],B[f]));
 ck("current_author_origins",B.source_origin===I.actual_source.sha&&B.audit_origin===I.actual_source.sha);
 ck("caller_counts_6_7_9",eq(A.endpoints.map(e=>A.explicit_argument_counts[e]),[6,7,9]));
 ck("raw_type_bytes_147_165_996",eq(A.endpoints.map(e=>H(A.raw_public_types[e]).bytes),[147,165,996]));
 const phy=block(s,"admissible_thirteen_eighteen_impossible"),act=block(s,"actual196_thirteen_eighteen_impossible"),main=block(s,"actual196_four_thirteen_eleven_one_incoming");
 ck("physical_pair_both_width_branches",phy.includes("by_cases hng : carry p L = 0")&&phy.includes("ng_zero_one_eighteen_impossible")&&phy.includes("growing_emission p L 1"));
 ck("physical_growth_head_and_emission_bound",phy.includes("have hp0 : p 0 = 12")&&phy.includes("(12+carry p (L-1))%10 ≤ 3")&&phy.includes("Nat.mod_lt (p 1)"));
 ck("actual_width4_positive_clock",act.includes("(hW : 4 ≤ W)")&&act.includes("canonical_clock_width_upper k W d hcanon")&&act.includes("have hk : 0 < k := by omega"));
 ck("actual_width4_same_predecessor",act.includes("actual_predecessor_four k W d hk hcanon hW")&&act.includes("((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)"));
 const ng18=block(s,"ng_zero_one_eighteen_impossible");
 ck("ng18_all_low_carry_cases",ng18.includes("a = 0 ∨ a = 1")&&ng18.includes("rw [ha0] at hl he")&&ng18.includes("rw [ha1] at he"));
 for(const n of ["ng_zero_one_eleven_scalar","ng_one_one_one_scalar"])ck("bounded_scalar_split:"+n,block(s,n).includes("a = 0 ∨ a = 1")&&block(s,n).includes("rcases haCases with ha0 | ha1"));
 const growing=block(s,"growing_four_thirteen_prefix");
 ck("growing_prefix_retains_high_quotient",growing.includes("u = (p 1+v)/10")&&growing.includes("rw [hu1] at he1 hback")&&growing.includes("p 1 = 18"));
 ck("main_reuses_same_actual_predecessor",main.includes("actual_predecessor k W d hk hcanon hW")&&main.includes("actual196_thirteen_eighteen_impossible (k-1) L p hcanP hL hp0 hp1"));
 ck("same_nongrowing_width",main.includes("have hLW : L = W")&&main.includes("simpa only [nextWidth,if_pos hng] using hnext")&&main.includes("subst L"));

 const ng=block(s,"nongrowing_four_thirteen_profile");
 for(const [width,eqn]of [[4,"p 0 = p 3"],[5,"p 1 = p 3"],[6,"p 2 = p 3"],[7,"carry p 3 = 0"],[8,"carry p 4 = 0"]])ck("exact_short_width_boundary:"+width,ng.includes("have hnot"+width+" : L ≠ "+width)&&ng.includes(eqn));
 ck("whole_new_same_witness_conclusion",main.includes("exact ⟨hW9,hk,by omega,p,hcanP,ha,hng,hnext,hjoin,hrow,hlo,hhi⟩"));
 ck("Task50_source_context",eq(H(I.task50_source),dep.context.source_pin));
 ck("Task50_current_genuine",eq(H(I.task50_genuine),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,dep.context.genuine[k]]))));
 ck("Task50_context_not_imported",dep.context.imported===false&&dep.context.actual_application.result_clock==="(Task50 original k-1)-1");
 ck("R134_consultation_disclosed",dep.consultation.agent==="/root/verification_access"&&dep.consultation.scope.includes("Three direct bounded algebra"));
 ck("native_pending",I.status.native_accepted===false&&I.status.proof_execution_count===0&&I.status.scalar_census_count===0);
 return C;
}
module.exports={reviewTask51};
