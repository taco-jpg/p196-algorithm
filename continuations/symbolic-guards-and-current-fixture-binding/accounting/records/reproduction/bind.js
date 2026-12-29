return function bindC52PhysicalAdoption(H,E,I){
const EXPECTED={"component":{"bytes":785907,"sha256":"4a737432dadb51bd7239c5ca9fb2a58049db4d72c6798333381b749d277e06f6","git_blob":"a464ceb6ec9df9a10dd985d9cb54fece4ef8e6c7"},"plan":{"bytes":502785,"sha256":"43b9a523e341a286c972c786e8762365347afdf3b8f6b69c0c9ac5cf9d8147ca","git_blob":"f73bc2f84f4be4d1e63a722e243b0ddd12e54130"},"DATA":{"bytes":335431,"sha256":"e013bf765152fc08a2e94fe7721b8762028e4641c08d4a9b9778fcc49caecf8b","git_blob":"f3a920116eae76d586a9fbb0aa3143e9841c9031"},"fit":{"bytes":2606,"sha256":"c5da6a12b89076ec9d7beae55c781770b9bdc10a5cc6e8006fec18046d6282cb","git_blob":"24af8c2ce4f6da9990908ce6c71feee045975c0e"},"contexts":{"bytes":103857,"sha256":"d801aa718c4d3037a3aec533dc5d5bb92af7f45e29d02587dd3d4ef9090351c5","git_blob":"37036ff51c94d82e7abb51866dafcd07535e870e"},"baselinePlan":{"bytes":497477,"sha256":"48422ad0cf2f98d7852f7980250b296c10aac26ad7657dde3193caa389072b5e","git_blob":"b8c8a02b045e135168f856d0673d0d39b2b95b90"},"baselineDATA":{"bytes":329405,"sha256":"ed37edd685431f0806ba2adf26d9530d01c4c21108f8aa9ed2353ecda6e4d3ab","git_blob":"9c8380a1512c317276e0c91e98ec9b67c7ed2368"},"preparation":{"bytes":864563,"sha256":"28050ea2d5db0b155974a07759735b1591b89e62190be1214542e68e682b7c19","git_blob":"5447cbc156c15f966c403053fbe9a2b182b6568a"},"preparationPeer":{"bytes":15073,"sha256":"bdabfd052dbd47f770b4e103daa647a389bb0ea9fe5cf285c1b79d4012718872","git_blob":"ea55f6d3a811977fd764929313b7fee56da62d31"},"physicalSource":{"bytes":666059,"sha256":"c98f3323773a6e6a2fbdb11efb792c06b4d5551d8e2a5c58abbebb7cf0fcff84","git_blob":"91192986f0937f4649a67c871f1c231ca8c9a9c5"},"physicalRootSource":{"bytes":424775,"sha256":"3a2cad87526d5d8192e119e951edbf2964f75d216bccb83dd3c776c29a73d6b5","git_blob":"a7139f3a591d3c9c93d86fc081bd2548a2a4e434"},"physicalPeer":{"bytes":8559,"sha256":"f59471a5060dcb108f480848aa85620e0f264083d0835700cd29d734a8cac048","git_blob":"753429528535c5f2c4c667b4f00b08b5f2ba51a5"},"physicalAdoption":{"bytes":4992,"sha256":"7e3fbe6b851e105029b54ee7a56d425057e5468a889715cae73a0c6a45be32a2","git_blob":"c37ed141dc3b20fe30ed11744905dd5ea9a6b11c"},"actualCommit":{"bytes":2154,"sha256":"fbdc407c39bef209ba9d91a158b92b6ca49b72d072e3026014db04d86827a01d","git_blob":"759b21df70fa81b95fd701280d6ff5bdf2a1f859"}};
const J=JSON.stringify,eq=(a,b)=>J(a)===J(b),clone=x=>JSON.parse(J(x)),ck=E.ck;
const samePin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
for(const [k,p]of Object.entries(EXPECTED))ck("exact whole input/"+k,typeof I[k]==="string"&&samePin(H.pin(I[k]),p));
const C=JSON.parse(I.component),P=JSON.parse(I.plan),D=JSON.parse(I.DATA),F=JSON.parse(I.fit),X=JSON.parse(I.contexts),BP=JSON.parse(I.baselinePlan),BD=JSON.parse(I.baselineDATA);
const A=JSON.parse(I.physicalAdoption),R=JSON.parse(I.physicalPeer),S=JSON.parse(I.preparation),SP=JSON.parse(I.preparationPeer),AC=JSON.parse(I.actualCommit);
const candidate={commit:"72c4b2f0d1f6f8898488598fcf34c2c31b147adb",tree:"f5034bd7ef1413d24d6ad28a96ec111a72ae0ac0"};
const parents=["b3abd19b1bfc7feceda2fcdf5bc63a598e6e3325","c3d4ef986ac53c248ef01d1e962c71c137eca7af"];
ck("actual provider commit tree and ordered parents",AC.sha===candidate.commit&&AC.tree.sha===candidate.tree&&eq(AC.parents.map(x=>x.sha),parents));
ck("genuine Root adoption",A.issuer==="/root"&&A.status==="ACCEPT_EXACT_PHYSICAL_MAIN35_WITH_PRESERVED_ORIGINAL_HISTORY"&&A.commit===candidate.commit&&A.tree===candidate.tree&&eq(A.ordered_parents,parents)&&A.verification.failed===0);
ck("exact Main35 evidence joins",samePin(A.source,H.pin(I.physicalSource))&&samePin(A.Root_source_review,H.pin(I.physicalRootSource))&&samePin(A.independent_review,H.pin(I.physicalPeer)));
ck("inert preparation peer exact",SP.status==="PASS_INDEPENDENT_INERT_C52_SOURCE_ONLY"&&samePin(SP.SOURCE,H.pin(I.preparation))&&SP.verification.own_failures===0);
for(const [k,v]of Object.entries({component:I.component,plan:I.plan,DATA:I.DATA,fit:I.fit,contexts:I.contexts}))ck("peer selected/"+k,samePin(S.selected[k],H.pin(v))&&samePin(SP.selected[k==="contexts"?"context_domains":k],H.pin(v)));
const evidence={physical_Root_SOURCE:H.pin(I.physicalRootSource),physical_ACTUAL:A.Root_actual_review,physical_independent_ACTUAL:H.pin(I.physicalPeer),physical_Root_adoption:H.pin(I.physicalAdoption)};
ck("all author-time current physical slots null",Object.keys(evidence).every(k=>C.source_context[k]===null&&P.current_main35_append[k]===null&&D.main35_accounting_append[k]===null));
ck("current candidate slots null",P.candidate===null&&D.candidate===null&&D.request_template.candidate===null);
ck("fixed physical scope",C.physical_operations===649&&C.logical_operations===649&&C.components.length===1&&C.components[0].entries.length===649&&P.counts.candidate_files===41812);
const status="INERT_C52_MAIN35_PHYSICAL_ADOPTION_BOUND_ACCOUNTING_RUNTIME_PENDING";
function literals(raw,role,ops){
 const before=raw,forward=[];
 for(const [path,old,next]of ops){const at=raw.indexOf(old);ck(role+"/unique preimage"+path,old.length>0&&old!==next&&at>=0&&raw.indexOf(old,at+old.length)<0);forward.push({path,offset_utf8:H.utf8(raw.slice(0,at)).length,before:old,after:next});raw=raw.slice(0,at)+next+raw.slice(at+old.length);}
 return E.verifyPair({role,unit:"UTF8 bytes; sequential exact literal substitutions",before:{identity:H.pin(before),complete_utf8:before},after:{identity:H.pin(raw),complete_utf8:raw},forward,inverse:[...forward].reverse().map(h=>({...h,before:h.after,after:h.before}))});
}
const indent=(v,n)=>J(v,null,2).replace(/\n/g,"\n"+" ".repeat(n));
const nextContext={...C.source_context,...evidence,current_physical_candidate:candidate,ordered_physical_parents:parents};
const oldTail="Actual candidate and complete map/history/runtime fit remain unbound.";
ck("known current qualification tail",C.qualification.endsWith(oldTail));
const nextQualification=C.qualification.slice(0,-oldTail.length)+"Physical adoption is bound to the exact Main35 candidate. Complete map/history/runtime fit and final execution remain unbound.";
const component=literals(I.component,"C52-physical-adoption-component",[
["/status",J(C.status),J(status)],
["/source_context",J("source_context")+": "+indent(C.source_context,2),J("source_context")+": "+indent(nextContext,2)],
["/qualification",J(C.qualification),J(nextQualification)]
]);
const append={...P.current_main35_append,component:component.after.identity,candidate,...evidence};
const pe=E.edit(I.plan,"C52-physical-adoption-plan");pe.replace(["status"],status);pe.replace(["candidate"],candidate);pe.replace(["parts"],[...P.parts.slice(0,48),component.after.identity]);pe.replace(["current_main35_append"],append);const plan=pe.finish();
const repin=new Map([[H.pin(I.plan).git_blob,plan.after.identity],[H.pin(I.component).git_blob,component.after.identity]]),aliases={};
for(const [key,value]of Object.entries(D.request_template.inputs)){const p=repin.get(key),newKey=p?p.git_blob:key;ck("alias collision/"+newKey,!Object.hasOwn(aliases,newKey));aliases[newKey]=p?{file:"objects/"+newKey+".json",identity:p}:clone(value);}
const de=E.edit(I.DATA,"C52-physical-adoption-DATA");de.replace(["status"],status);de.replace(["candidate"],candidate);de.replace(["source_plan"],plan.after.identity);de.replace(["request_template","candidate"],candidate);de.replace(["request_template","plan"],plan.after.identity);de.replace(["request_template","inputs"],aliases);de.replace(["main35_accounting_append"],{...append,current_plan:plan.after.identity});const data=de.finish();
const CA=JSON.parse(component.after.complete_utf8),PA=JSON.parse(plan.after.complete_utf8),DA=JSON.parse(data.after.complete_utf8);
ck("literal649 preservation rows and container",eq(CA.components,C.components));
ck("literal48 earlier parts",P.parts.length===49&&PA.parts.length===49&&eq(PA.parts.slice(0,48),BP.parts)&&eq(PA.parts.slice(0,48),P.parts.slice(0,48)));
ck("exact177 inherited aliases",Object.keys(BD.request_template.inputs).length===177);
for(const [k,v]of Object.entries(BD.request_template.inputs))ck("inherited alias/"+k,eq(aliases[k],v));
ck("180 total aliases and only two replacements",Object.keys(aliases).length===180&&Object.keys(aliases).filter(k=>!Object.hasOwn(D.request_template.inputs,k)).length===2&&Object.keys(D.request_template.inputs).filter(k=>!Object.hasOwn(aliases,k)).length===2);
const overlay=P.current_main35_append.physical_overlay;ck("literal overlay alias",eq(aliases[overlay.git_blob],D.request_template.inputs[overlay.git_blob]));
for(const [k,v]of Object.entries(C))if(!["status","source_context","qualification"].includes(k))ck("literal component/"+k,eq(CA[k],v));
for(const [k,v]of Object.entries(C.source_context))if(!Object.hasOwn(evidence,k))ck("literal source_context/"+k,eq(CA.source_context[k],v));
for(const [k,v]of Object.entries(P))if(!["status","candidate","parts","current_main35_append"].includes(k))ck("literal plan/"+k,eq(PA[k],v));
for(const [k,v]of Object.entries(P.current_main35_append))if(!["component","candidate",...Object.keys(evidence)].includes(k))ck("literal append/"+k,eq(PA.current_main35_append[k],v));
for(const [k,v]of Object.entries(D))if(!["status","candidate","source_plan","request_template","main35_accounting_append"].includes(k))ck("literal DATA/"+k,eq(DA[k],v));
for(const [k,v]of Object.entries(D.request_template))if(!["candidate","plan","inputs"].includes(k))ck("literal request/"+k,eq(DA.request_template[k],v));
const sizes=Object.values(aliases).map(x=>x.identity.bytes),sum=sizes.reduce((a,b)=>a+b,0),max=Math.max(...sizes),oldSum=Object.values(D.request_template.inputs).reduce((n,x)=>n+x.identity.bytes,0),baseSum=Object.values(BD.request_template.inputs).reduce((n,x)=>n+x.identity.bytes,0);
ck("remeasured old fit",oldSum===167943723&&oldSum===F.total_declared_bytes);
ck("exact two-descriptor delta",sum===oldSum+component.after.identity.bytes-component.before.identity.bytes+plan.after.identity.bytes-plan.before.identity.bytes);
ck("unchanged selected descriptor caps",sum<=F.limits.aggregate_input_bytes&&max<=F.limits.per_input_bytes&&180<=F.limits.aliases&&50<=F.limits.components&&PA.counts.candidate_files<=F.limits.tracked&&PA.counts.change_records<=F.limits.logical_operations);
ck("24 plus exact current candidate25 bootstrap contexts",X.current_bootstrap_fixed_commits.length===24&&!X.current_bootstrap_fixed_commits.includes(candidate.commit)&&new Set([...X.current_bootstrap_fixed_commits,candidate.commit]).size===25&&F.bootstrap_context_limit===40);
const FA={...F,status:"INERT_SELECTED_INPUTS_WITH_PHYSICAL_ADOPTION_ACCOUNTING_RUNTIME_PENDING",total_declared_bytes:sum,maximum_declared_input_bytes:max,incremental_declared_bytes:sum-baseSum,bootstrap_candidate:candidate,current_component:component.after.identity,current_plan:plan.after.identity,current_DATA:data.after.identity,physical_evidence:evidence,current_physical_candidate:candidate,preparation_source:H.pin(I.preparation),preparation_independent_review:H.pin(I.preparationPeer),qualification:F.qualification+" Exact current physical candidate and its four evidence joins are now bound. The retained context-domain file is the literal inert preparation snapshot; the explicit current bootstrap candidate here supplies the25th context. This does not establish final checkpoint-history or runtime fit."};
const fit=E.wholePair("C52-physical-adoption-fit",I.fit,J(FA,null,2)+"\n");
const mutableFit=new Set(["status","total_declared_bytes","maximum_declared_input_bytes","incremental_declared_bytes","bootstrap_candidate","current_component","current_plan","current_DATA","qualification"]);
for(const [k,v]of Object.entries(F))if(!mutableFit.has(k))ck("literal fit/"+k,eq(FA[k],v));
for(const k of ["native31","docs32","final_candidate","final_INPUT","authority","actual_map","complete_final_fit","actual_runtime"])ck("append null/"+k,PA.current_main35_append[k]===null&&DA.main35_accounting_append[k]===null);
for(const k of ["native31","documentation32","final_candidate","final_INPUT","authority","actual_runtime"])ck("component null/"+k,CA[k]===null);
for(const k of ["checkpoint_history_complete_domain","complete_map_bytes","complete_output_fit","complete_custody_fit","complete_final_context_fit","native31","docs32","final_candidate","final_INPUT","authority","actual_runtime"])ck("fit null/"+k,FA[k]===null);
ck("unchanged authority and worker selection",DA.request_template.execution_authority===null&&eq(DA.current_reader_selection,D.current_reader_selection)&&eq(DA.worker_source_manifest,D.worker_source_manifest)&&eq(PA.required_runtime_source_contexts,P.required_runtime_source_contexts));
const pairs=[component,plan,data,fit];
return{schema:"p196.accounting.C52.genuine-physical-adoption-binding.v1",status:"INERT_PHYSICAL_ADOPTION_BOUND_NO_RUNTIME_ACCEPTANCE",candidate,ordered_parents:parents,evidence,component,plan,data,fit,pairs,measurement:{parts:49,components:50,aliases:180,logical_operations:23325,physical_leaf_operations:23328,derived_files:41812,declared_input_bytes:sum,old_declared_input_bytes:oldSum,declared_input_byte_delta:sum-oldSum,maximum_input_bytes:max,serialized_DATA_bytes:data.after.identity.bytes,bootstrap_fixed:24,bootstrap_with_candidate:25,complete_checkpoint_history:null,complete_map:null,actual_worker:null,actual_native:null},checks:E.checks};
};