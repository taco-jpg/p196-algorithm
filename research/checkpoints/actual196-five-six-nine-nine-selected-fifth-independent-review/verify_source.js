function review(input,H){
 const {source,audit,api,closure,preparation}=input.candidate;
 const checks=[],test=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const normalized=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob??p.blob});
 const samePin=(a,b)=>eq(normalized(a),normalized(b));
 const pair=r=>({source:normalized(r.source),object:normalized(r.object),imports:r.imports});
 const declaration=(s,n)=>{const i=s.search(new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m"));if(i<0)return"";const rest=s.slice(i);const m=/\n(?:private theorem|theorem|def|#print axioms|end )/.exec(rest);return (m?rest.slice(0,m.index):rest).trim();};
 test("entire_source_and_audit",samePin(H(source),api.source)&&samePin(H(audit),api.audit));
 const ep=api.endpoints[0],mark="theorem "+ep.local_name,start=source.indexOf(mark),end=source.indexOf(" := by",start);
 test("one_complete_224_byte_original_actual_type",api.endpoints.length===1&&(source.match(/^theorem /gm)||[]).length===1&&source.slice(start+mark.length,end)===ep.raw_type&&H(ep.raw_type).bytes===224&&samePin(H(ep.raw_type),ep.raw_type_pin));
 test("original_actual_inputs_no_extra_history_premise",ep.raw_type.includes("(hW : 6≤W)")&&ep.raw_type.includes("(hy : y=1 ∨ y=2 ∨ y=6)")&&ep.raw_type.includes("Canonical (orbit 196 k) digits W")&&ep.raw_type.includes("[5,6,9,9,y]"));
 test("eight_inputs_and_complete_public_type_audit",eq(ep.arguments,["k","W","y","digits","hW","hy","can","word"])&&audit.includes("example"+ep.raw_type+" := by\n  exact "+ep.local_name+" "+ep.arguments.join(" ")));
 test("exact_three_definitions",api.definitions.length===3&&eq(api.definitions.map(d=>d.pin.bytes),[926,1008,570])&&(source.match(/^def /gm)||[]).length===3);
 for(const d of api.definitions){
  test("whole_definition:"+d.local_name,declaration(source,d.local_name)===d.declaration&&samePin(H(d.declaration),d.pin));
  test("whole_definition_audit:"+d.local_name,audit.includes(d.declaration.split(" : Prop :=\n")[1]+" := Iff.rfl"));
 }
 test("five_definition_equivalences_and_axioms",(audit.match(/:= Iff\.rfl/g)||[]).length===5&&audit.includes("#print axioms "+ep.name));
 test("no_proof_escape",!/\b(sorry|admit|native_decide|unsafe|axiom|implemented_by|extern)\b/.test(source+"\n"+audit));
 const supplierMap=new Map(preparation.sources.map(s=>[s.module,s]));
 for(const s of preparation.sources)test("whole_accepted_supplier:"+s.key,samePin(H(s.body),s.pin));
 for(const x of preparation.interfaces){const s=supplierMap.get(x.module);test("complete_imported_header:"+x.name,!!s&&samePin(s.pin,x.source)&&s.body.includes(x.declaration+" :="));}
 test("fourteen_complete_imported_headers",preparation.interfaces.length===14);
 for(const d of api.complete_inherited_predicates){const body=supplierMap.get(d.module)?.body,local=d.declaration.match(/^def (\S+)/)[1];test("entire_accepted_parent:"+local,body!==undefined&&declaration(body,local)===d.declaration&&samePin(H(d.declaration),d.pin)&&audit.includes(d.declaration.split(" : Prop :=\n")[1]+" := Iff.rfl"));}
 for(const n of["prefix_take","four_of_five","image_five","actual_five_predecessor"])test("credited_existing_generic_helper:"+n,declaration(source,n)===declaration(preparation.generic_plumbing_original,n));
 const maps=[input.known_accepted,input.original_m267.accepted_providers,input.original_cp162.accepted_provider_closure].map(rows=>new Map(rows.map(r=>[r.module,r])));
 const provenance=closure.map(r=>({module:r.module,matches:maps.map(m=>!!m.get(r.module)&&eq(pair(m.get(r.module)),pair(r)))}));
 test("all_provider_pairs_match_independent_original_metadata",closure.length===144&&provenance.every(r=>r.matches.some(Boolean)),{known:provenance.filter(r=>r.matches[0]).length,m267:provenance.filter(r=>r.matches[1]).length,cp162:provenance.filter(r=>r.matches[2]).length,unmatched:provenance.filter(r=>!r.matches.some(Boolean))});
 const direct=[...source.matchAll(/^import (\S+)/gm)].map(m=>m[1]),providers=new Map(closure.map(r=>[r.module,r])),seen=new Set(),active=new Set(),holes=[],cycles=[];
 function visit(m){if(["Std","Init","Lean"].includes(m))return;if(active.has(m)){cycles.push(m);return;}if(seen.has(m))return;const r=providers.get(m);if(!r){holes.push(m);return;}active.add(m);r.imports.forEach(visit);active.delete(m);seen.add(m);}
 direct.forEach(visit);
 test("minimal_144_accepted_closure_without_pending",providers.size===144&&seen.size===144&&holes.length===0&&cycles.length===0&&api.accepted_provider_count===144&&api.pending_dependency_count===0,{direct,reachable:seen.size,holes,cycles});
 for(const key of["M255","LowSmall","LowGrowing"]){
  const receipt=JSON.parse(preparation.accepted_receipts[key]),supplier=preparation.sources.find(s=>s.key===key),row=providers.get(supplier.module);
  if(key==="M255")test("accepted_original_three_stages:"+key,receipt.status==="COMPILE_REPLAY_FULL_AUDIT_PASS"&&samePin(receipt.source,row.source)&&samePin(receipt.object,row.object)&&receipt.result.stages.length===3&&receipt.result.stages.every(s=>s.status==="PASS"&&s.returncode===0&&s.only_permitted_axioms&&s.inputs_unchanged&&s.providers_unchanged));
  else test("accepted_original_three_stages:"+key,receipt.status==="PASSED"&&receipt.target.module===supplier.module&&samePin(receipt.target.source,row.source)&&samePin(receipt.object,row.object)&&receipt.stages.length===3&&receipt.stages.every(s=>s.status==="passed"&&s.exit_code===0&&!s.wall_timeout)&&receipt.same_object_unchanged&&receipt.input_files_unchanged);
 }
 test("LowGrowing_independent_original_receipt_exact",input.original_low_growing_text===preparation.accepted_receipts.LowGrowing&&samePin(H(input.original_low_growing_text),{bytes:7134,sha256:"5d11f22e031acf80e0a0a7d5f6d0035f380ead729fef5463d1072e2e87abac89",git_blob:"74d485c74dc62290442538db803c75bb6b14da2f"}));
 const receipt=JSON.parse(input.original_low_growing_text);
 test("LowGrowing_original_full_audit_standard_axioms",receipt.audited_public_theorems===4&&receipt.terminal_identity_errors.length===0&&Object.values(receipt.imported_axioms).every(v=>v.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)))&&receipt.target.endpoints.includes("Actual196OneGrowthFirstHitSeventeenLowGrowingRestriction.actual_fourteen_one_seventeen_positive_impossible"));
 const div=x=>Math.floor(x/10),mod=x=>x%10;
 function ng(word){let states=[{q:[],low:[0],high:[0]}];for(const target of word){const next=[];for(const st of states)for(let q=0;q<19;q++)for(let h=0;h<2;h++){const low=st.low.at(-1),high=st.high.at(-1);if(div(q+h)===high&&mod(q+low)+mod(q+h)===target)next.push({q:st.q.concat(q),low:st.low.concat(div(q+low)),high:st.high.concat(h)});}states=next;}return states.filter(st=>st.q[0]>0);}
 function growing(word){let states=[];for(let q=1;q<19;q++)if(1+mod(q)===word[0])states.push({q:[q],low:[0,div(q)],high:[1]});for(let j=1;j<word.length;j++){const next=[];for(const st of states)for(let q=0;q<19;q++)for(let h=0;h<2;h++){const previous=st.q.at(-1),low=st.low.at(-1),high=st.high.at(-1);if(div(previous+h)===high&&mod(q+low)+mod(previous+h)===word[j])next.push({q:st.q.concat(q),low:st.low.concat(div(q+low)),high:st.high.concat(h)});}states=next;}const result=[];for(const st of states)for(let h=0;h<2;h++)if(div(st.q.at(-1)+h)===st.high.at(-1))result.push({...st,high:st.high.concat(h)});return result;}
 const canonical=rows=>rows.map(x=>JSON.stringify(x)).sort();
 const independent=[];
 for(const y of[1,2,6]){
  const target=[5,6,9,9,y],n=ng(target),g=growing(target);
  const rejectedNG=n.filter(x=>eq(x.q.slice(0,4),[2,13,4,4])),keptNG=n.filter(x=>!eq(x.q.slice(0,4),[2,13,4,4]));
  const expectedNG=[0,1].map(b=>({q:[2,13,9,4+5*b,Math.floor((y-b)/2)],low:[0,0,1,1,b,0],high:[0,1,0,0,0,(y-b)%2]}));
  test("NG_complete_physical_rows:"+y,rejectedNG.length===1&&eq(rejectedNG[0].q,[2,13,4,4,10+Math.floor(y/2)])&&eq(canonical(keptNG),canonical(expectedNG)),{raw:n.length,kept:keptNG.length});
  const rejectedG=g.filter(x=>eq(x.q.slice(0,3),[14,1,17])),keptG=g.filter(x=>!eq(x.q.slice(0,3),[14,1,17]));
  const expectedG=[];
  for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let z=0;z<2;z++)for(let h=0;h<2;h++)if(b<=a&&(y!==1||z<=c)&&(y!==1||z!==1||h===1))expectedG.push({q:[14,1+9*a,8+9*b,1+9*c,y-1+9*z],low:[0,1,a,b,c,z],high:[1,a,b,c,z,h]});
  test("G_complete_physical_rows:"+y,eq(canonical(keptG),canonical(expectedG)),{raw:g.length,kept:keptG.length});
  test("accepted_exclusions_exact_same_source:"+y,rejectedNG.every(x=>x.q[3]<=8)&&rejectedG.every(x=>x.q[3]>=1));
  independent.push({y,target,raw_nongrowing:n,raw_growing:g,removed_nongrowing:rejectedNG,retained_nongrowing:keptNG,removed_growing:rejectedG,retained_growing:keptG});
 }
 const ngCount=independent.reduce((n,r)=>n+r.retained_nongrowing.length,0),gpCount=independent.reduce((n,r)=>n+r.retained_growing.length,0),gCount=independent.reduce((n,r)=>n+new Set(r.retained_growing.map(x=>x.q.join(","))).size,0);
 test("both_modes_all_six_NG_pairs_all_63_G_ports_all_33_G_words",ngCount===6&&gpCount===63&&gCount===33,{ngCount,gpCount,gCount});
 test("single_predecessor_chosen_and_retained",source.includes("actual_five_predecessor k W digits hW can")&&source.includes("refine ⟨can,word,hW,hy,age,previous,K,pcan,ad,room,width,join,?_⟩"));
 test("correct_same_source_obstruction_calls",source.includes("(k-1) K 4 previous (by omega) (by decide) pcan forbidden4")&&source.includes("(k-1) K (1+9*c) previous (by omega) (by omega) pcan four"));
 test("common_own_width_clock_full_map",api.definitions[2].declaration.includes("Admissible K (columnSum previous K) ∧ 5≤K")&&api.definitions[2].declaration.includes("∀ i, i<W → nextColumns (columnSum previous K) K i=columnSum digits W i")&&source.includes("have age : 2≤k := by omega"));
 test("NG_mode_before_width_equality",source.includes("have equal : K=W := by simpa [nextWidth,zero] using width")&&source.includes("word sourceWord zero equal"));
 test("G_terminal_is_physical_cut_K_minus_5",source.includes("let n := DecimalDigits.carry q (K-5)")&&source.includes("change z=(y-1+9*z+n)/10 at reverse4"));
 test("NG_high_index_K_minus_5",source.includes("show K-1-4=K-5 by omega] at emitted4")&&source.includes("high5 : DecimalDigits.carry q (K-5)=(y-b)%2"));
 test("G_shifted_emission_uses_K_minus_4",source.includes("change extended q K (K-4)=(1+9*c+DecimalDigits.carry q (K-4))%10 at delay3"));
 test("no_compile_claim",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_invocations===0);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"P196_M269_DISTINCT_SOURCE_REVIEW_V1",status:"SOURCE_REVIEW_NOT_NATIVE_VERIFICATION",passed:checks.length-failed.length,failed:failed.length,checks,source:H(source),audit:H(audit),independent_finite:independent,provider_provenance:provenance,native_invocations:0,accepted_provider_builds:0,accepted_provider_replays:0,p196_resolved:false};
}
if(typeof module!=="undefined")module.exports={review};
