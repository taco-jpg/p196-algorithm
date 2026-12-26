function validate(i,H) {
 const checks=[]; const ck=(id,p)=>{checks.push({id,passed:!!p});if(!p)throw Error(id);};
 const d=i.docs,s=i.source,old=d["RootEightPhaseThirtyFiveZeroTwoFollowing.lean"];
 const m=JSON.parse(d["manifest.json"]),a=JSON.parse(d["accepted_api_bindings.json"]),c=JSON.parse(i.core);
 const x=H.inspectLeanSource(s),y=H.inspectLeanSource(old),r=JSON.parse(d["registry.json"]);
 ck("current_source_pin",H.sha256(s)==="a661874e40d30720608ecb34da42ddd5db37ac55a0087ed9b92bc7dbde856a0a"&&H.utf8(s).length===16724);
 ck("current_blob",H.gitBlobOfText(s,H.utf8)==="f5760d255014b903c987ba203c28b9027e47fe19");
 ck("old_source_pin",H.sha256(old)==="073f7426eaeb0add67530023694eba34b390b830c8b6ec8110695161a03ac966");
 ck("old_manifest",H.sha256(d["manifest.json"])==="321f4dd93cb13fbfc9e691e7f6e0492bc4031c0fd265ef8b6832bb597f3f959d");
 ck("old27files",Object.keys(d).length===27);
 ck("old255948bytes",Object.values(d).reduce((n,t)=>n+H.utf8(t).length,0)===255948);
 ck("manifest26unique",m.files.length===26&&new Set(m.files.map(q=>q.path)).size===26);
 for(const q of m.files){const t=d[q.path];ck("file:"+q.path,typeof t==="string");ck("sha:"+q.path,H.sha256(t)===q.sha256);ck("size:"+q.path,H.utf8(t).length===q.bytes);ck("blob:"+q.path,H.gitBlobOfText(t,H.utf8)===q.git_blob);}
 ck("manifest_total",m.files.reduce((n,q)=>n+q.bytes,0)===m.total_utf8_bytes);
 ck("single_inverse",s.split(i.delta.new_text).length===2&&old.split(i.delta.old_text).length===2);
 ck("exact_inverse",s.replace(i.delta.new_text,i.delta.old_text)===old);
 ck("exact_forward",old.replace(i.delta.old_text,i.delta.new_text)===s);
 ck("preventive_not_observed",i.delta.status==="SOURCE_ONLY_PREVENTIVE_REWRITE_ORDER_SUCCESSOR");
 ck("eight_headers",Object.keys(x.declarations).length===8);
 for(const[n,v]of Object.entries(y.declarations))ck("same_header:"+n,x.declarations[n]?.header===v.header);
 const hh=JSON.parse(d["complete_headers.json"]);ck("recorded8headers",hh.all_headers.length===8&&hh.all_headers.every(h=>Object.values(x.declarations).some(v=>v.header.endsWith(" :=")&&v.header.slice(0,-3)===h)));
 ck("two_registry_eps",r.endpoints.length===2);
 for(const e of r.endpoints)ck("registry:"+e.name,x.declarations[e.name]?.header.slice(0,-3)===e.complete_header);
 ck("two_audits",JSON.stringify(x.audits)===JSON.stringify(r.endpoints.map(e=>e.name)));
 ck("single_accepted_import",JSON.stringify(x.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNineSecondSources"]));
 ck("core580pin",H.sha256(i.core)==="dce19637a90aaf8c549e5485f772c1541a8ce3b091b9250849ce5f646e8ce8e0");
 ck("core580count",c.accepted_count===580&&c.pairs.length===580);
 ck("15supporttuples",a.tuples.length===15);
 for(const q of a.tuples){const t=d[q.support_path],p=c.pairs.find(z=>z.module===q.module);ck("supplier:"+q.module,!!p&&typeof t==="string");ck("supplier_sha:"+q.module,p.source_sha256===q.source_sha256&&H.sha256(t)===q.source_sha256);ck("supplier_object_metadata:"+q.module,p.object_sha256===q.object_sha256);ck("supplier_imports:"+q.module,JSON.stringify(p.imports)===JSON.stringify(q.imports)&&JSON.stringify(t.split("\n").filter(z=>z.startsWith("import ")).map(z=>z.slice(7).trim()))===JSON.stringify(q.imports));ck("supplier_bytes_blob:"+q.module,H.utf8(t).length===q.source_bytes&&H.gitBlobOfText(t,H.utf8)===q.git_blob);}
 const api=JSON.parse(d["api_contracts.json"]),support=Object.keys(d).filter(p=>p.startsWith("support/"));
 ck("15_complete_api_contracts",Object.keys(api).length===15);
 for(const[k,t]of Object.entries(api))ck("complete_api:"+k,support.some(p=>d[p].includes(t)));
 ck("true_phase36_inlet",api.phase36AfterFourteen.includes("digits M 1++[2+exitCarry M 1]"));
 ck("true_phase36_reverse0",api.phase36AfterFourteen.includes("(14+exitCarry M.reverse 0)%10"));
 ck("true_phase38_inlet",api.phase8Prefix.includes("digits W 1++[w+exitCarry W 1]"));
 ck("true_phase38_border7",api.phase8Prefix.includes("(7+exitCarry W.reverse 0)"));
 const markers={
 terminal4:"0 1)=V++[4]",terminal8:"Q 38=R++[8]",terminal16:"phase8Prefix (Q 38) 8=Q 39++[16]",
 both_parent_predicates:"Head12CompleteTrace Q ∧ FortyThreeSixSourceTrace Q ∧\n      ZeroTwoFollowingTrace Q",
 actual_c:"let c := exitCarry A.reverse 1",actual_d:"let d := exitCarry T.reverse 0",
 actual_q:"let q := exitCarry N.reverse 0",actual_m:"have hm : m=e+1",actual_n:"let n := 2*m+d",
 actual_p:"Z.tail.headD 0=(n+1)%10+2+(n+q)/10",m_bound6:"have hm6 : m≤6",
 actual_inlet0:"have hjd : j/10=0 := Nat.div_eq_of_lt hjlt",
 low1_quotient:"(b+(a+1)/10)%10+(a+exitCarry (b::A).reverse 0)%10",
 nil_J:"| nil => exact False.elim (hJne rfl)",nil_V:"have hz : (0:Nat)=6 := hV6",
 nil_Vtail:"| nil => exact False.elim (hVtailne rfl)",
 same_V:"have hsame : T37=V := (List.cons.inj (h37other.symm.trans h37)).2",
 same_Q39:"have hmap38 : phase8Prefix R 8=Q 39 := hZword.symm.trans h39.symm",
 bounded_Q36_17th:"obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb36,_⟩ := h31",
 actual_c_suffix:"exitCarry (Q 35).tail.tail.tail.reverse 1=exitCarry A.reverse 1",
 actual_d_suffix:"exitCarry (Q 37).tail.tail.tail.reverse 0=exitCarry T.reverse 0",
 accepted_terminal_factor:"phase38_terminal_eight_factor R hR"};
 for(const[k,t]of Object.entries(markers))ck("source_interface:"+k,s.includes(t));
 ck("post_shape_simp",s.includes(i.delta.new_text)&&!s.includes(i.delta.old_text));
 ck("A_T_N_empty_permitted",!r.endpoints[0].complete_header.includes("A≠[]")&&!r.endpoints[0].complete_header.includes("T≠[]")&&!r.endpoints[0].complete_header.includes("N≠[]"));
 ck("no_holes_eval_native",!/(\bsorry\b|\badmit\b|^\s*axiom\s|#eval|native_decide)/m.test(s));
 ck("exact_options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(t=>s.includes(t)));
 const prefix="research/checkpoints/ffba-left-tail-verified52/phase35-zero-two-following-source-20261223/";
 ck("actual_old_commit",i.commit.sha==="62b054b492c9e82461c04efcae7c0ddb24686c4d");
 ck("actual27_added",i.commit.files.length===27&&i.commit.files.every(q=>q.status==="added"&&q.filename.startsWith(prefix)));
 for(const[p,t]of Object.entries(d))ck("actual_path:"+p,i.commit.files.some(q=>q.filename===prefix+p&&q.sha===H.gitBlobOfText(t,H.utf8)));
 const ar=JSON.parse(d["accepted580_review.json"]);
 ck("actual580_reviewpin",H.sha256(d["accepted580_review.json"])==="4d6ad5947cb100f45d8792a4501044c67d1d171165bad9b69b8ecf51d423d283");
 ck("actual580_review_scope",ar.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&ar.actual_execution_accepted_count===579&&ar.accepted_count===580&&ar.proof_calls===0);
 ck("actual580_corepin",ar.outputs["core580.json"].sha256===H.sha256(i.core));
 return {status:"PASS_DATA_HASH_SOURCE_API_ONLY",checks_passed:checks.length,checks,compiler_calls:0,checker_calls:0,object_reads:0,numerical_census_calls:0,source_executed:false,mathematics_review:"Full manual source/API review reported separately"};
}
