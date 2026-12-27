"use strict";
const {H,U,T}=new Function(input.build_input.engine+input.build_input.parser+"return {H,U,T};")();
const checks=[];
function check(name,pass,evidence=null){checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);}
const compact=s=>s.replace(/\s+/g,"");
function matchPin(raw,p,name){check(name,JSON.stringify(H.textPin(raw))===JSON.stringify(p),p);}
function application(s,marker,stop){const at=s.indexOf(marker);if(at<0)throw Error("application "+marker);const tail=s.slice(at+marker.length);const end=tail.indexOf(stop);if(end<0)throw Error("application boundary "+marker);return tokens(tail.slice(0,end).trim());}
function tokens(s){const out=[];let i=0;const close={")":"(","]":"[","}":"{"};while(i<s.length){while(/\s/.test(s[i]||"")&&i<s.length)i++;if(i>=s.length)break;const a=i;if("([{".includes(s[i])){const st=[s[i++]];while(st.length&&i<s.length){const c=s[i++];if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==close[c])throw Error("argument delimiter");}if(st.length)throw Error("unclosed argument");}else{while(i<s.length&&!/\s/.test(s[i]))i++;}out.push(s.slice(a,i));}return out;}
function record(s,marker){const at=s.indexOf(marker);if(at<0)throw Error("record absent");let p=at+marker.length;while(/\s/.test(s[p]))p++;if(s[p]!=="(")throw Error("record parenthesis");let d=0;for(let z=p;z<s.length;z++){if(s[z]==="(")d++;else if(s[z]===")"&&--d===0)return s.slice(p+1,z);}throw Error("unclosed record");}
const out=new Function(input.builder)()(input.build_input),i=input.build_input;
for(const [key,raw] of Object.entries(out)){check("Deterministic full output "+key,raw===input.expected_outputs[key]);matchPin(raw,input.expected_pins[key],"Exact current "+key);}
for(const [key,raw] of Object.entries(input.context))matchPin(raw,input.context_pins[key],"Exact context "+key);
matchPin(i.parent_source,i.authority.parent.source,"Parent source authority");
matchPin(i.parent_audit,i.authority.parent.audit,"Parent audit authority");
matchPin(i.common_current_source,i.authority.common_current.source,"Current common module source");
matchPin(i.frontier_source,i.authority.frontier.source,"Current Root frontier source");
const name="actual196_older_third_group3_forward_necessity",s=U.signature(out.source,name),a=U.signature(out.audit,"audit","example");
const ps=U.signature(i.parent_source,"actual196_older_third_column_seven"),pa=U.signature(i.parent_audit,"audit","example");
const delta=JSON.parse(out.delta),meta=JSON.parse(out.endpoints);
check("All24 original public binder bytes retained",s.names.length===24&&s.binderText===ps.binderText,s.names);
check("All24 original literal-audit binder bytes retained",a.names.length===24&&a.binderText===pa.binderText);
check("No added F15 or group3 caller premise",!s.binderText.includes("columnSum f U 5")&&!s.names.includes("hGroup")&&!s.names.includes("hF15"));
const sx=T.split(s.returnType,"∧"),ax=T.split(a.returnType,"∧");
check("Exactly two top-level public conjuncts",sx.length===2);
check("Exactly two top-level literal conjuncts",ax.length===2);
check("Entire original public result is first conjunct",T.strip(sx[0])===ps.returnType);
check("Entire original expanded audit result is first conjunct",T.strip(ax[0])===pa.returnType);
check("SAME public tail inverse exact",U.one(sx[1],delta.added_same_witness_conjunct,"","source inverse")===delta.source_old_tail);
check("SAME literal tail inverse exact",U.one(ax[1],delta.added_same_witness_conjunct,"","audit inverse")===delta.audit_old_tail);
check("Original public tail bound",delta.source_old_tail===T.split(ps.returnType,"∧").at(-1));
check("Original expanded tail bound",delta.audit_old_tail===T.split(pa.returnType,"∧").at(-1));
check("Added conjunct source/audit identical",U.count(sx[1],delta.added_same_witness_conjunct)===1&&U.count(ax[1],delta.added_same_witness_conjunct)===1);
check("No replacement of old uniform conclusion",sx[1].includes(i.old_uniform_extra)&&ax[1].includes(i.old_uniform_extra));
check("Conclusion guard retains same W prefix and F5",delta.added_same_witness_conjunct.startsWith(" ∧\n                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →\n                    columnSum f U 5 = 15 →"));
const common=U.signature(i.common_current_source,"physical_fifteen_forward_necessity"),frontier=U.signature(i.frontier_source,"residual_third_forward_seventh_frontier");
const map={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)"};
const fmap={x:"(columnSum x T)",w:"(columnSum w Q)",v:"(columnSum v R)",s:"(columnSum s P)",m:"(columnSum m N)",k:"(columnSum k K)",P:"T",Q:"Q"};
check("Common whole25 result appears literally",delta.added_same_witness_conjunct.includes(U.replaceNames(common.returnType,map)));
check("Frontier whole34 result appears literally",delta.added_same_witness_conjunct.includes(U.replaceNames(frontier.returnType,fmap)));
check("Frontier old26 conclusion retained",T.split(frontier.returnType,"∧").length===2);
check("Common25 source/proof inverse to original exact",U.decl(i.common_initial_source,"physical_fifteen_forward_necessity").trim()===U.decl(i.common_current_source,"physical_fifteen_forward_necessity").trim());
const commonReview=JSON.parse(input.context.common_review),parentReview=JSON.parse(input.context.parent_review);
check("Actual common dependency independent96+17 bound",commonReview.check_count===96&&commonReview.finding_count===17&&commonReview.status==="PASS_SOURCE_ONLY");
check("Actual parent independent935+24 bound",parentReview.passed===935&&parentReview.findings.length===24&&parentReview.source_pins.actual_source.git_blob===i.authority.parent.source.git_blob);
check("Common unused44 excluded",meta.qualification.common_current_unused44.includes("not invoked"));
check("Root frontier not assigned native acceptance",meta.qualification.frontier_source_only===true);
for(const n of ["fourth_quadruple","fourth_x_last"])check("Literal parent table helper "+n,U.decl(out.source,n)===U.decl(i.parent_source,n));
check("Literal shared canonical helper",U.decl(out.source,"same_canonical_next_columns").trim()===i.canonical_edge_helper.trim());
check("Exactly three private helpers",(out.source.match(/^private theorem /gm)||[]).length===3);
check("Single public theorem",(out.source.match(/^theorem /gm)||[]).length===1);
check("Single complete imported-audit example",(out.audit.match(/^example\b/gm)||[]).length===1);
const imports=out.source.match(/^import .+$/gm)||[];
check("Exact three source imports",JSON.stringify(imports)===JSON.stringify(meta.imports.map(x=>"import "+x)));
check("Imported audit binds current module",out.audit.startsWith("import "+meta.module+"\n"));
for(const o of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("Preserved option "+o,out.source.includes("set_option "+o)&&out.audit.includes("set_option "+o));
check("Explicit required lexical scopes",["DecimalZeroGap","OverflowCarryNormalization","CarryHistory"].every(n=>out.source.split("\n").some(x=>x.startsWith("open ")&&x.includes(n))));
const noncomments=out.source.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"").replace(/#print axioms[^\n]*/g,"");
check("No proof holes, new axioms or unsafe/native evaluator",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(noncomments));
check("No unavailable strong-induction/by_contra names",!out.source.includes("Nat.strong_induction_on")&&!/\bby_contra\b/.test(noncomments));
check("No proof-local alias for actual columns",!out.source.slice(s.end).includes("let "));
const proof=out.source.slice(s.end),sourceParentCall=application(proof,"ActualElevenOlderThirdColumnSeven.actual196_older_third_column_seven","\n  have hCZero");
check("Complete original24 call exact",JSON.stringify(sourceParentCall)===JSON.stringify(ps.names));
check("Actual C nongrowth projection exact",T.compact(T.at(ps.returnType,delta.c_zero_projection))==="carry (columnSum c C) C = 0",delta.c_zero_projection);
check("No assumed C nongrowth",proof.includes("hCurrent."+delta.c_zero_projection.join(".")));
const rows=record(delta.source_old_tail,"∃ (j k : Nat → Nat) (J K : Nat),"),rp=T.split(rows,"∧");
check("Complete J/K record has15 fields",rp.length===15);
const rowExpected=["Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","J = C","K = J","wordPrefix (columnSum j J) 5 = [2,7,1,8,4]","wordPrefix (columnSum k K) 5 = [1,3,10,13,11]","carry (columnSum j J) J = 0","carry (columnSum k K) K = 0","columnSum k K 5 = 12","carry (columnSum k K) 6 = 1","carry (columnSum j J) 6 = 0","carry (columnSum c C) 6 = 1","carry (columnSum b B) 6 = 0","backCarry (columnSum j J) J 6 = 1"];
for(let j=0;j<rowExpected.length;j++)check("SAME J/K field "+j,compact(rp[j])===compact(rowExpected[j]));
check("Both F5 rows remain in inherited record",rp[14].includes("columnSum f U 5 = 6")&&rp[14].includes("columnSum f U 5 = 15"));
const mr=record(delta.source_old_tail,"∃ (m : Nat → Nat) (N : Nat),"),mp=T.split(mr,"∧");
check("Complete M record has12 fields",mp.length===12);
for(const [j,t] of [[0,"Canonical (orbit 196 (t-8)) m N"],[1,"K = N+1"],[2,"L = N+4"],[3,"13 ≤ N"],[4,"17 ≤ L"],[6,"carry (columnSum m N) N = 1"]])check("SAME M field "+j,compact(mp[j])===compact(t));
check("Original growing M map retained",compact(mp[7])===compact("(∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i)"));
check("Both M5 matched carry cases retained",mp[11].includes("columnSum m N 5 = 6")&&mp[11].includes("columnSum m N 5 = 15"));
check("Wrong F5 branch uses typed unequal numerals",proof.includes('(by decide : (6 : Nat) ≠ 15)\n        (hSix.1.symm.trans hF15)'));
check("Wrong M5 branch uses typed unequal numerals",proof.includes('(by decide : (6 : Nat) ≠ 15)\n        (hSix.1.symm.trans hM5)'));
for(const n of ["hJN : J = N+1","hCN : C = N+1","hNQ : N = Q","ht27 : 27 ≤ t"])check("Internal width/time fact "+n,proof.includes(n));
check("Numeric time bound comes from original canonical d",proof.includes("numeric196_width_bounds t")&&proof.includes("(orbit 196 t) d z L D hd hz"));
for(const [old,next] of [[7,6],[6,5]]){check("Exact orbit_add namespace "+old,proof.includes("LychrelCertificates.orbit_add 196 (t-"+old+") 1"));check("Exact time successor equality "+old,proof.includes("t-"+old+"+1 = t-"+next+" by omega"));}
check("No incorrect orbit_add namespace",!proof.includes("Lychrel196.orbit_add"));
check("Exact K to J canonical source",proof.includes("(orbit 196 (t-7)) k j K J hk hjStep"));
check("Exact J to C canonical source",proof.includes("(orbit 196 (t-6)) j c J C hj hcStep"));
for(const target of ["hMK6","hKJ6","hJC6","hMK7","hMK7Q"])check("Actual point-map derivation "+target,proof.includes("have "+target+" :"));
const args25=application(proof,"OlderThirdSecondProfileSeventhExclusion.physical_fifteen_forward_necessity","\n\n  have hLastAt");
const expected25=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","N","hmAdm","hkN","hjN","hcN","(by omega)","hMGrow","hKZeroN","hJZeroN","hCZeroN","hMK6","hKJ6","hJC6","hM5","hMLow","hKLow","hJLow","hCLow","hKBackN","hJBackN","hCBackN"];
check("Complete25 invocation exact",JSON.stringify(args25)===JSON.stringify(expected25),args25);
const args34=application(proof,"ResidualThirdForwardSeventhFrontier.residual_third_forward_seventh_frontier","\n  exact ⟨hForward, hSeventh⟩");
const expected34=["(columnSum x T)","(columnSum w Q)","(columnSum v R)","(columnSum s P)","(columnSum m N)","T","Q","hxAdm","hwAdm","hvAdmQ","hsAdmQ","(by omega)","hQT","hXGrow","hWRecord.2.2.2.1","hvZeroQ","hsZeroQ","(fun i hi => hXW i (by omega))","hWV","hVS","hSM","hGroup","hVPrefix","hSPrefix","hM5","hLast","(columnSum k K)","hmQ","hkQ","hMGrowQ","hMK7Q","hMLow","hMChoice","hKBack7Q"];
check("Complete34 invocation exact",JSON.stringify(args34)===JSON.stringify(expected34),args34);
const cpath=T.path(common.returnType,"backCarry k (N+1) 7=0");
check("K back7 exact common projection",JSON.stringify(cpath)===JSON.stringify([2,2,2,2,1]),cpath);
check("M choice exact common final projection",T.compact(T.at(common.returnType,[2,2,2,2,2,2,2])).includes("m 6=8"));
check("N/Q transport on K back7 explicit",proof.includes("simpa only [hNQ] using hForward.2.2.2.2.1"));
check("Full common/frontier results returned",proof.includes("exact ⟨hForward, hSeventh⟩"));
for(const n of ["representation_next","canonical_admissible","numeric196_width_bounds","orbit_add"])check("Foundation API "+n,!!input.context.foundation.match(new RegExp("(?:theorem|def) "+n+"\\b")));
check("Canonical agreement source exact",H.textPin(input.context.prefix_source).git_blob==="bddb63494cb05566e4013ecc37bb0ad00c35c7d6");
check("Complete canonical agreement type bound",input.context.prefix_source.includes("L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i"));
check("Shared canonical helper correct result direction",i.canonical_edge_helper.includes("(hrep i (by omega)).symm.trans (hcols i (by omega))"));
check("Full audit queries exact endpoint",["#check @","#print ","#print axioms "].every(p=>out.audit.includes(p+meta.module+"."+name)));
check("Full literal audit applies all24 in order",out.audit.slice(a.end).trim()===":= by\n  exact "+meta.module+"."+name+"\n    "+ps.names.join(" "));
check("Metadata source/audit pins exact",JSON.stringify(meta.source)===JSON.stringify(H.textPin(out.source))&&JSON.stringify(meta.audit)===JSON.stringify(H.textPin(out.audit)));
check("Metadata full24 public/literal headers exact",meta.endpoints[0].complete_public_header===s.header&&meta.endpoints[0].complete_literal_audit===a.header&&meta.full_endpoints===1&&meta.full_arguments[0]===24);
let widthInstances=0;for(let n=13;n<=40;n++){const l=n+4,minT=2*l-7;check("Numeric width/time join "+n,minT>=27&&n+1>7);for(let t=minT;t<minT+4;t++)check("Adjacent time subtraction "+n+"/"+t,Math.max(0,t-7)+1===Math.max(0,t-6)&&Math.max(0,t-6)+1===Math.max(0,t-5));widthInstances++;}
const findings=[
 "All original24 public binders are byte-identical; r=6, D5=14, the third C prefix, group3 W prefix and F5=15 remain conclusion-side.",
 "The complete original6af result, including both F5 arms and all earlier canonical histories, is the first conjunct.",
 "The added conclusions sit inside the existing SAME J/K/M/S/V/W/X witnesses; no witness is reselected.",
 "The exact unconditional C nongrowth field is projected from the whole parent.",
 "J=C=K=N+1 is derived from retained width records; the M/K growing and J/K/C nongrowing clocks are unchanged.",
 "The original numeric196 width theorem and canonical width agreement derive t>=27 internally.",
 "K to J and J to C are joined through actual adjacent orbit times, representation_next and canonical_columns_agree.",
 "The shared canonical helper and both finite table helpers are literal pinned source copies.",
 "F5=15 selects the retained K/C reflected-six cuts with typed numeral contradictions; the other inherited arm remains available.",
 "The M profile supplies M5=15 and lowM6=1 internally; no M reflected-six premise is added.",
 "The full25 call returns K6=14, J6=C6=9, C-next6=0 and all three reflected-seven cuts.",
 "Both M6=8 and M6=17 alternatives remain correlated with their reflected-six and lower-seven carries.",
 "The same M->K map supplies column7; N=Q transports all eight additional full34 inputs.",
 "The entire full34 result, including its original26 conclusion, is retained literally.",
 "The M6=8 frontier and both M6=17 seventh-column branches are retained without scalar or full-word enumeration.",
 "All current forward constraints are consequences under F5=15; no global group3 exclusion or persistent recurrence is claimed.",
 "The fully expanded imported audit preserves the complete previous literal audit and both complete new supplier results.",
 "The common25 independent96+17 and parent935+24 records are bound separately; they were not conflated with this author check.",
 "The unused common44 endpoint is not called; the Root full34 supplier remains source-only pending its separate review/native.",
 "Bounded width arithmetic checks corroborate the concrete index joins only, not Lean elaboration.",
 "Every source/audit output is deterministic from the complete frozen input and has an exact inverse back to the whole parent.",
 "No host, native, provider-original, candidate or ref action is claimed."
];
return {schema:"p196-actual-group3-forward-author-review-v1",status:"PASS_AUTHOR_SOURCE_ONLY",checks,check_count:checks.length,findings,finding_count:findings.length,outputs:Object.fromEntries(Object.entries(out).map(([k,v])=>[k,H.textPin(v)])),scope:{module:meta.module,full_endpoints:1,arguments:[24],common25_call:args25,frontier34_call:args34,parent_report:i.authority.parent.independent_report,common_report:H.textPin(input.context.common_review),frontier_status:"SOURCE_ONLY",width_instances:widthInstances},qualifications:{native:0,host:0,provider_original:0,ref:0,source_peer_pending:true,no_new_scalar_census:true}};
