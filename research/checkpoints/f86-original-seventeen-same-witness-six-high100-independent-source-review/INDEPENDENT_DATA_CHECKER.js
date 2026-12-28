function verifyHigh100Original17Independent(files,H,evidence){
const records=[];
const check=(name,value,detail=null)=>records.push({check:name,pass:!!value,detail});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=x=>H.fingerprint(x);
const fp=x=>({bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1,mode:x.mode});
const J=name=>JSON.parse(files[name]);
const norm=x=>x.replace(/\s+/g," ").trim();
const decls=function decls(t){const ms=[...t.matchAll(/^(?:(private|protected|noncomputable)\s+)?(theorem|lemma|abbrev|def|example)\s*([A-Za-z_][A-Za-z0-9_'.]*)?/gm)];return ms.map((m,i)=>{let end=ms[i+1]?.index??t.length;const other=t.slice(m.index,end).search(/^(?:#print|end\s|namespace\s)/m);if(other>=0)end=m.index+other;const raw=t.slice(m.index,end);return{kind:m[2],name:m[2]==="example"?"example":m[3],start:m.index,end,text:raw,header:raw.split(":=")[0].trimEnd(),body:raw.slice(raw.indexOf(":=")+2).trim()};});};
const strip=function strip(t){t=t.trim();for(;;){if(t[0]!=="(")return t;let dep=0,end=-1;for(let i=0;i<t.length;i++){if(t[i]==="(")dep++;if(t[i]===")")dep--;if(dep===0){end=i;break;}}if(end!==t.length-1)return t;t=t.slice(1,-1).trim();}};
const splitTop=function splitTop(t,op){t=strip(t);let dep=0;for(let i=0;i<t.length;i++){if("([{".includes(t[i]))dep++;if(")]}".includes(t[i]))dep--;if(dep===0&&t.startsWith(op,i))return[t.slice(0,i).trim(),t.slice(i+op.length).trim()];}return null;};
const D=(t,n)=>{const d=decls(t).find(x=>x.name===n);if(!d)throw Error("Missing declaration "+n);return d;};
function headerParts(header){
 const rest=header.replace(/^(?:(?:private|protected|noncomputable)\s+)?(?:theorem|lemma|abbrev|def)\s+\S+\s*/,"").replace(/^example\s*/,"");
 const groups=[];let i=0,colon=-1;
 while(i<rest.length){
  if(/\s/.test(rest[i])){i++;continue;}
  if(rest[i]===":"){colon=i;break;}
  if(!"({[".includes(rest[i]))throw Error("Unexpected header token "+rest.slice(i,i+24));
  const start=i;let dep=0;
  do{if("({[".includes(rest[i]))dep++;if(")}]".includes(rest[i]))dep--;i++;}while(i<rest.length&&dep>0);
  groups.push(rest.slice(start,i));
 }
 if(colon<0)throw Error("Missing result colon");
 const names=groups.flatMap(x=>x.slice(1,-1).split(":")[0].trim().split(/\s+/));
 return{groups,names,result:rest.slice(colon+1).trim()};
}
function takeTerms(t,n){
 const terms=[];let i=0;
 while(terms.length<n){
  while(/\s/.test(t[i]||"")&&i<t.length)i++;
  if(i>=t.length)throw Error("Too few application terms");
  const start=i;
  if("([{".includes(t[i])){let dep=0;do{if("([{".includes(t[i]))dep++;if(")]}".includes(t[i]))dep--;i++;}while(i<t.length&&dep>0);}
  else{while(i<t.length&&!/\s/.test(t[i]))i++;}
  terms.push(t.slice(start,i));
 }
 return{terms,rest:t.slice(i)};
}
function guards(t){let n=0,a;while((a=splitTop(t,"→"))){n++;t=a[1];}return{count:n,conclusion:t};}
const ids=J("SOURCE_AND_AUDIT_IDENTITIES.json");
const sf="source/"+ids.module.replace(/\./g,"/")+".lean";
const s=files[sf],a=files["audit/FullTypeAudit.lean"],p=files["reference/PARENT_SOURCE.lean.txt"],pa=files["reference/PARENT_LITERAL_AUDIT.lean.txt"],pc=files["reference/PARENT_CORE_SOURCE.lean.txt"];
const types=J("PUBLIC_TYPES.json"),st=J("reference/HIGH100_SUPPLIER_PUBLIC_TYPES.json"),sourceDecl=D(s,ids.endpoint.split(".").pop()),auditDecl=D(a,"example"),sourceHead=headerParts(sourceDecl.header),auditHead=headerParts(auditDecl.header);
const oldName="actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_upper_four_six_rows_support";
const pd=D(p,oldName),parentHead=headerParts(pd.header),frame=D(s,"same_original_witness_high100_port"),oldFrame=D(pc,"same_original_witness_exit_ports");
for(const row of evidence.rows)check("complete current frozen body: "+row.file,same(pin(files[row.file]),fp(row))&&evidence.whole_reads[row.file].actual_git_blob===row.git_blob_sha1);
check("33-file exact candidate packet tree",evidence.rows.length===33&&H.buildGitTree(evidence.rows.map(x=>({...x,path:x.file})),H).sha===evidence.publication.candidate.packet_tree);
check("current raw sole-parent/tree",evidence.raw.parents.length===1&&evidence.raw.parents[0].sha===evidence.publication.candidate.parent&&evidence.raw.tree.sha===evidence.publication.candidate.tree);
check("exact 33 additions with no outside changes",evidence.delta.files.length===33&&evidence.rows.every(r=>evidence.delta.files.some(x=>x.filename===evidence.publication.candidate.root+"/"+r.file&&x.status==="added"&&x.sha===r.git_blob_sha1)));
check("source and audit identity declarations",same(pin(s),ids.source)&&same(pin(a),ids.audit));
check("source-only flags have no object or authority",ids.status==="SOURCE_ONLY_UNCOMPILED"&&ids.native_executions===0&&J("CURRENT_SOURCE_AUTHORITY.json").new_native_authority===null);
check("exact two checked imports",same([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneUpperFourSixRowsSupport","SeventeenOneU26OneReturn40SixHigh100Exclusion"]));
check("literal audit imports only current endpoint module",same([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[ids.module]));
check("complete source/literal header metadata",types.public_source_header===sourceDecl.header&&types.public_literal_header===auditDecl.header);
check("actual original17 telescope is byte-exact to checked parent",same(sourceHead.groups,parentHead.groups)&&sourceHead.names.length===17&&sourceHead.names.filter(x=>x.startsWith("h")).length===14,{names:sourceHead.names});
check("literal audit original17 telescope is exact",same(auditHead.groups,sourceHead.groups));
check("exact five outer implication guards",guards(sourceHead.result).count===5&&guards(auditHead.result).count===5&&sourceHead.result.replace("FullHigh100Conclusion","FullSixRowConclusion")===parentHead.result);
check("source complete parent first conjunct",D(s,"FullHigh100Conclusion").body==="FullSixRowConclusion t d L ∧ GuardedHigh100WitnessConclusion t d L");
check("same extended witness retained intact",D(s,"High100Witness").body==="ExtendedWitness t d a p L V W ∧ High100GuardedPort d a p L V W");
check("nine selected guards and three exclusions unchanged",D(s,"GuardedHigh100WitnessConclusion").body.replace("High100Witness","ExtendedWitness")===D(p,"GuardedExtendedWitnessConclusion").body&&guards(D(s,"GuardedHigh100WitnessConclusion").body).count===9);
check("U26 one and U27 nine are returned guards",guards(D(s,"High100GuardedPort").body).count===5&&D(s,"High100GuardedPort").body==="Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →\n  Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 1 →\n  columnSum d L 27 = 9 →\n  High100Result (columnSum a V) (columnSum p W) (columnSum d L) V W L");
check("parent ExtendedWitness/PackedWitness projections",D(pc,"ExtendedWitness").body==="PackedWitness t d a p L V W ∧ FullNineGuardedPort d a p L V W"&&D(pc,"PackedWitness").body==="ParentWitness t d a p L V W ∧ LegacyGuardedPorts d a p L V W");
let projected=D(pc,"ParentWitness").body;
for(let k=0;k<4;k++)projected=splitTop(projected,"∧")[0];
check("four left projections recover SAME Forward26Witness",strip(projected)==="Forward26Witness t d a p L V W");
check("actual proof uses exact witnessed projections",sourceDecl.body.includes("have hParent : ParentWitness t d a p L V W := hExisting.1.1")&&sourceDecl.body.includes("have hForward : Forward26Witness t d a p L V W := hParent.1.1.1.1"));
check("actual proof returns original selected a,p,V,W and hExisting",sourceDecl.body.includes("refine ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hExisting, ?_⟩")&&!/\b(?:Classical\.choose|choose)\b/.test(sourceDecl.body));
const expectedOriginal=["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree","hUfour","hUfive","hUseven","hUeight","hUnine"];
const parentCall=takeTerms(sourceDecl.body.split("."+oldName+"\n")[1],22);
check("complete prior original17 plus five-guard application",same(parentCall.terms,expectedOriginal));
const auditTail=auditDecl.body.slice(auditDecl.body.indexOf("("+ids.endpoint+"\n"));
const auditCall=takeTerms(auditTail.slice(1+ids.endpoint.length).replace(/\)\s*$/,""),22);
check("literal original17 plus five-guard application exact",same(auditCall.terms,expectedOriginal)&&auditCall.rest.trim()===""&&norm(auditTail)==="("+ids.endpoint+" "+expectedOriginal.join(" ")+")"&&auditDecl.body.startsWith("by\n  intro hUfour hUfive hUseven hUeight hUnine\n  exact (full_quantified_high100_exact_iff t d L).mp"));
for(const row of J("EXACT_PRIVATE_COPIES.json").copies)check("unchanged complete private helper "+row.name,D(s,row.name).text===D(pc,row.name).text&&same(pin(D(s,row.name).text),fp(row)));
const adapt=J("FRAME_ADAPTATION.json");
check("frame complete before/after pins",same(pin(pc),adapt.supplier_core)&&same(pin(oldFrame.text),adapt.original_declaration)&&same(pin(frame.text),adapt.current_declaration));
check("frame input telescope unchanged",same(headerParts(frame.header).groups,headerParts(oldFrame.header).groups));
let forward=oldFrame.text;
for(let i=0;i<adapt.operations.length;i++){const op=adapt.operations[i];const unique=forward.split(op.before).length===2;check("unique frame forward edit "+(i+1),unique);forward=forward.replace(op.before,op.after);}
check("five forward edits recover entire current frame",adapt.operations.length===5&&forward===frame.text);
let inverse=frame.text;
for(let i=adapt.operations.length-1;i>=0;i--){const op=adapt.operations[i];const unique=inverse.split(op.after).length===2;check("unique frame inverse edit "+(i+1),unique);inverse=inverse.replace(op.after,op.before);}
check("entire inverse recovers checked frame",inverse===oldFrame.text);
const supplier=D(files["reference/HIGH100_SUPPLIER_SOURCE.lean.txt"],st.endpoint.split(".").pop());
const supplierLiteral=D(files["reference/HIGH100_SUPPLIER_LITERAL_AUDIT.lean.txt"],"literal_same_u26_one_return40_six_high100_excluded");
const supplierHead=headerParts(supplier.header);
check("actual50 source and literal full headers are independently bound",types.complete_supplier_source_header===supplier.header&&types.complete_supplier_literal_header===supplierLiteral.header&&st.complete_source_header===supplier.header&&st.complete_literal_audit_header===supplierLiteral.header);
check("actual50 complete parameter telescope",supplierHead.names.length===50&&same(supplierHead.names,st.actual_parameters)&&same(st.actual_parameters,types.supplier_actual_parameters));
const expectedActual=["(columnSum a V)","(columnSum p W)","(columnSum d L)","V","W","L","hA","hP","hUad","hTad","hRad","hQad","hB","hV26","hWV","hLW","hGrowA","hGrowP","hAP","hPU","hA0","hA24","hAl25","hP25","hPl25","hcU","hcT","hcR","hg","h0","h1","hsmall","hQ20twelve","hQ21ten","hQ22seventeen","hQ23one","hQ24nine","hQ25nine","hOne24.1","hOne24.2.1","hR23","hOne24.2.2","hU25","hT25","hR25","hUh26","hTh26","hRh26","hU26one","hU27nine"];
const callMarker="exact "+st.endpoint+"\n",callCount=frame.text.split(callMarker).length-1,call=takeTerms(frame.text.split(callMarker)[1],50);
check("single complete actual50 application, no extra term",callCount===1&&same(call.terms,expectedActual)&&call.rest.trim()==="",{parameter_argument_pairs:st.actual_parameters.map((x,i)=>({parameter:x,argument:call.terms[i]}))});
check("entire actual50 source result copied",D(s,"High100Result").body===supplierHead.result);
check("entire actual50 literal result copied",D(a,"LiteralHigh100Result").body===headerParts(supplierLiteral.header).result);
check("all twelve inherited supplier guards stay inside conclusion",guards(D(s,"High100Result").body).count===12&&st.retained_conclusion_guards===12);
check("two exact high100 consequences remain conditional",D(s,"High100Result").body.endsWith("(Q U L 42=15 → Q U L 44=15 → U 46=4 →\n      U 49≠7 ∧ (Q U L 48=3 → Q U L 49≠6))"));
const oldAliases=decls(pa).filter(x=>x.name?.startsWith("LiteralShare_FullAudit_"));
check("exact full set of 65 transparent parent literal aliases",oldAliases.length===65&&decls(a).filter(x=>x.name?.startsWith("LiteralShare_FullAudit_")).length===65);
for(const d of oldAliases)check("literal alias "+d.name,D(a,d.name).text===d.text);
check("entire literal parent remains first conjunct",D(a,"LiteralPriorConclusion").body===D(pa,"LiteralFullConclusion").body&&D(a,"LiteralHigh100Conclusion").body.startsWith("LiteralPriorConclusion t d L ∧"));
let guard=splitTop(D(pa,"LiteralFullConclusion").body,"∧")[1];
for(let i=0;i<9;i++)guard=splitTop(guard,"→")[1];
for(let i=0;i<3;i++)guard=splitTop(guard,"∧")[1];
check("literal selected witness prefix exact",strip(guard).startsWith("∃ (a p : Nat → Nat) (V W : Nat),"));
const literalWitness=strip(guard).slice(strip(guard).indexOf(",")+1).trim();
check("entire selected literal ExtendedWitness retained",strip(literalWitness)===strip(D(a,"LiteralExtendedWitness").body));
const sourceGuard=D(s,"High100GuardedPort").body.replace("High100Result","LiteralHigh100Result");
check("literal High100Witness retains same history and exact guarded appendix",norm(D(a,"LiteralHigh100Witness").body)===norm("LiteralExtendedWitness t d a p L V W ∧\n  ("+sourceGuard+")"));
const literalGuard=D(s,"GuardedHigh100WitnessConclusion").body.replace("High100Witness","LiteralHigh100Witness");
check("literal full conclusion keeps same nine-guard existential",norm(D(a,"LiteralHigh100Conclusion").body)===norm("LiteralPriorConclusion t d L ∧\n  "+literalGuard));
check("transparent equivalence bridge is exactly Iff.rfl",D(a,"full_quantified_high100_exact_iff").body==="Iff.rfl"&&D(a,"full_quantified_high100_exact_iff").header.endsWith(": FullHigh100Conclusion t d L ↔ LiteralHigh100Conclusion t d L"));
check("no new trusted placeholder or opaque declaration",!/\b(?:sorry|admit|axiom|opaque|unsafe|native_decide)\b/.test(s+"\n"+a));
check("only expected declarations and axiom queries",decls(s).length===10&&decls(a).length===72&&s.includes("#print axioms "+ids.endpoint.split(".").pop())&&a.includes("#print axioms "+ids.endpoint)&&a.includes("#print axioms full_quantified_high100_exact_iff"));
const authority=J("CURRENT_SOURCE_AUTHORITY.json"),pp=J("reference/PARENT_CHECKED_PUBLICATION.json"),hp=J("reference/HIGH100_CHECKED_PUBLICATION.json"),pr=J("reference/PARENT_NATIVE_REPORT.json"),hr=J("reference/HIGH100_NATIVE_REPORT.json"),pcmp=J("reference/PARENT_CHECKED_COMPONENTS.json");
check("exact checked parent authority pair",authority.parent.checked_commit==="7eeec4a0b8512b2c7d1888e82f6f869b1cc61895"&&authority.parent.readback_commit==="448d74b144e38349d64ecfcaee829bfd93ee853d"&&pp.commit===authority.parent.checked_commit&&pp.readback_commit===authority.parent.readback_commit);
check("exact checked high100 authority pair",authority.supplier.checked_commit==="2217fd6cefb44d4a8bfdce9a6ab2eb4482fcf409"&&authority.supplier.readback_commit==="12558372e92e8687afef170cf04fffc99bee706b");
const pi=J("reference/PARENT_INPUT_BINDINGS.json"),hi=J("reference/HIGH100_INPUT_BINDINGS.json"),union=J("EXACT_OBJECT_DEPENDENCY_UNION.json");
check("parent core/source/audit bound to completed six-stage report",same(pin(pc),pr.sources.core.binding)&&same(pin(p),pr.sources.source.binding)&&same(pin(pa),pr.sources.audit.binding)&&same(pr.sources,pi.sources));
check("high100 source/literal audit bound to completed three-stage report",same(pin(files["reference/HIGH100_SUPPLIER_SOURCE.lean.txt"]),hr.sources.source.binding)&&same(pin(files["reference/HIGH100_SUPPLIER_LITERAL_AUDIT.lean.txt"]),hr.sources.audit.binding)&&same(hr.sources,hi.sources));
check("saved parent six stages and original17 completion",pr.status==="PASS_BOTH_COMPONENTS_SIX_STAGES"&&pr.stages.length===6&&pr.stages.every(x=>x.returncode===0&&x.timed_out===false&&x.input_postcheck_completed===true)&&pr.full_original196_endpoint_compiled===true);
check("saved high100 three stages remain separate actual50 completion",hr.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&hr.stages.length===3&&hr.stages.every(x=>x.returncode===0&&x.timed_out===false)&&hr.full_original196_endpoint_compiled===false);
check("saved query reports use only standard axioms",pr.stages.concat(hr.stages).every(x=>x.query_reports.every(y=>y.axioms.every(z=>["Classical.choice","Quot.sound","propext"].includes(z)))));
check("parent native report and checked-component descriptor exact",same(pin(files["reference/PARENT_NATIVE_REPORT.json"]),fp(pcmp.native_report))&&pcmp.components.length===2&&pcmp.original_binders===17&&pcmp.original_premises===14&&pcmp.conclusion_implications===5);
const objectMap=new Map(),conflicts=[],common=[];
function add(module,binding,origin){const old=objectMap.get(module);if(old){if(!same(old.binding,binding))conflicts.push(module);old.origins.push(origin);}else objectMap.set(module,{binding,origins:[origin]});}
for(const x of pi.objects)add(x.relative_path.replace(/\.olean$/,"").replace(/\//g,"."),x.binding,"parent");
for(const x of hi.objects){if(objectMap.has(x.module))common.push(x.module);add(x.module,x.binding,"supplier");}
check("current input cohorts 228 and 93 with 89 exact overlaps",pi.objects.length===228&&hi.objects.length===93&&common.length===89&&conflicts.length===0);
for(const [module,x] of Object.entries(pr.components))add(module,x.object,"parent checked output");
for(const [module,x] of Object.entries(hr.components))add(module,x.object,"high100 checked output");
const mismatch=union.objects.filter(x=>!objectMap.has(x.module)||!same(objectMap.get(x.module).binding,x.binding)).map(x=>x.module);
check("all 235 declared objects exactly equal two checked input cones plus three outputs",objectMap.size===235&&union.objects.length===235&&new Set(union.objects.map(x=>x.module)).size===235&&mismatch.length===0&&conflicts.length===0,{parent_inputs:228,supplier_inputs:93,common:89,new_checked_parent_outputs:2,checked_high100_outputs:1,mismatches:mismatch});
check("all three imported result identities are exact saved same-object stages",Object.entries(pr.components).concat(Object.entries(hr.components)).every(([module,x])=>pr.stages.concat(hr.stages).filter(y=>y.module===module).length===3&&pr.stages.concat(hr.stages).filter(y=>y.module===module).every(y=>same(y.object,x.object))));
check("union explicitly avoids current physical/native/pool claims",union.global_pool_admission===false&&union.new_source_compiled===false&&union.object_restorations===0&&union.native_executions===0&&authority.original153_closed_cost_is_separate===true);
for(const [file,row] of Object.entries(evidence.origin_whole))check("exact checked-origin source binding "+file,row.whole_text_exact===true&&same(pin(files[file]),fp(row)));
for(const [file,row] of Object.entries(evidence.reused_high_origins))check("prior independent whole-origin reuse "+file,row.exact_text===true&&same(pin(files[file]),fp(row.binding)));
const ar=J("AUTHOR_DATA_REPORT.json"),recipe=J("AUTHOR_DATA_INPUT_RECIPE.json");
check("author157 report authenticated without executing author code",ar.checks===157&&ar.passed===157&&ar.failed===0&&ar.records.length===157&&ar.records.every(x=>x.pass===true)&&ar.native_executions===0&&ar.historical_suites_rerun===0);
check("author recipe retains exact checker/report and input identities",same(pin(files["AUTHOR_DATA_CHECKER.py"]),fp(recipe.checker))&&same(pin(files["AUTHOR_DATA_REPORT.json"]),fp(recipe.report))&&recipe.ordered_input_texts.every(x=>same(pin(files[x.path]),fp(x)))&&recipe.current_runs===1);
const side=JSON.parse(evidence.author_side.content);
check("author source readback candidate and all33 current rows",side.candidate.commit===evidence.publication.candidate.commit&&side.physical_rows.length===33&&side.physical_rows.every(x=>evidence.rows.some(r=>r.file===(x.path||x.file)&&same(fp(r),fp(x)))));
check("exact author readback raw tree and two additions",evidence.side_raw.parents.length===1&&evidence.side_raw.parents[0].sha===evidence.publication.candidate.commit&&evidence.side_raw.tree.sha===evidence.publication.readback.tree&&evidence.side_delta.files.length===2&&evidence.side_delta.files.every(x=>x.status==="added"&&x.filename.startsWith(evidence.publication.readback.root+"/")));
check("whole author sidecar declared binding",same(pin(evidence.author_side.content),fp(evidence.publication.readback))&&evidence.author_side.sha===evidence.publication.readback.git_blob_sha1);
const sourceClaim=J("ACTUAL_SOURCE_CLAIM.json").task;
check("frozen source issuance correctly separate from peer/native scopes",sourceClaim.agentNumber===468&&sourceClaim.owner==="bowen"&&sourceClaim.fence===1&&sourceClaim.taskId==="p196-f86-original17-same-witness-six-high100-attachment"&&authority.claim_status==="Frozen Root issuance snapshot, not a queried current lease");
return {schema:1,status:records.every(x=>x.pass)?"PASS_INDEPENDENT_SOURCE_DATA_ONLY":"FAIL_INDEPENDENT_SOURCE_DATA_ONLY",checks:records.length,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,records,native_executions:0,author_suite_executions:0,source_compiled:false};
}
