
function reproduceJoin411(P){
 const B=JSON.parse(P.helper_bundle),H=Function(B.helpers.find(x=>x.name==="H").body)();
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const need=(ok,msg)=>{if(!ok)throw Error(msg);};
 need(H.ident(P.helper_bundle).git_blob==="a09797d2f9611d8017875203ccac83ac80b259cd","helper bundle identity");
 for(const h of B.helpers)need(same(H.ident(h.body),h.identity),"helper identity "+h.name);
 const helper=n=>B.helpers.find(x=>x.name===n).body;
 const E=Function(helper("E")+";return {apiDecl,publicExample,binderArgs,decl};")();
 const R=Function(helper("R")+";return {topBoundary,maskLeanPreservingLength};")();
 const X=Function(helper("X")+";return assertionBlocks;")();
 const F=Function(helper("F")+";return {rightSpineFields,proofTupleNames};")();
 need(H.ident(P.original_manifest).git_blob==="62e15e5a42db7d230dfeca1141c75adf30a8c2a7","original manifest identity");
 need(H.ident(P.selected_manifest).git_blob==="9f9d04a967b23c5d4ad052320d0e412e0a1b0ed9","selected manifest identity");
 const M=JSON.parse(P.original_manifest),S=JSON.parse(P.selected_manifest),O=P.original_inputs;
 for(const[k,m]of Object.entries(M.inputs))need(same(H.ident(O[k]),m.identity),"original input "+k);
 need(same(H.ident(P.core_checker),S.checkers.core_and_original_custody),"core checker identity");
 need(same(H.ident(P.audit_checker),S.checkers.audit_delta),"audit checker identity");
 need(same(H.ident(P.corrigendum_checker),S.checkers.corrected_custody),"corrigendum checker identity");
 need(same(H.ident(P.corrigendum_complete),S.corrigendum_complete),"corrigendum carrier");
 need(same(H.ident(P.corrigendum_receipt),S.corrigendum_receipt),"corrigendum receipt");
 const C=JSON.parse(P.corrigendum_complete),I={...O};
 for(const[k,m]of Object.entries(S.selected_overrides)){
  const r=C.records.find(x=>x.path===m.path);
  need(!!r&&same(H.ident(r.body),m.identity),"selected override "+k);I[k]=r.body;
 }
 const f=Function(P.core_checker+";return {check411,check411Custody};")();
 const core=f.check411(I,H,E,R,X,F),custody=f.check411Custody(O,H);
 const delta=Function(P.audit_checker+";return check411AuditCorrection;")()(O.PUBLIC,O.FULL,I.PUBLIC,I.FULL,H,E,R,X);
 const corr=Function(P.corrigendum_checker+";return check411Corrigendum;")()(O,I,P.corrigendum_complete,P.corrigendum_receipt,H);
 const reports={selected_core:core,original_custody:custody,audit_delta:delta,corrected_custody:corr};
 const pins={selected_core:"1900238349ffac6950ea38ef699f51679e31d51f",original_custody:"0abb487616bb8f910b930f3511b37a70f0b0f9c0",audit_delta:"b244e0b4799bf94a38bf8f4d3a23f832d020c343",corrected_custody:"7b338ae95c6df0af009434b70366307c73396130"};
 const identities={};for(const[k,r]of Object.entries(reports)){identities[k]=H.ident(JSON.stringify(r,null,2)+"\n");need(identities[k].git_blob===pins[k],"exact saved result "+k);need(r.comparisons===r.passed,"failed comparison "+k);}
 const total=Object.values(reports).reduce((n,r)=>n+r.comparisons,0);
 need(total===1375,"aggregate count");
 return{schema:"p196.review392.join411.saved-reproduction.v1",status:"EXACT_REPRODUCTION_SOURCE_API_ONLY_UNCOMPILED",comparisons:total,passed:total,components:Object.fromEntries(Object.entries(reports).map(([k,r])=>[k,{comparisons:r.comparisons,passed:r.passed,identity:identities[k]}])),source:H.ident(I.SOURCE),selected_public:H.ident(I.PUBLIC),selected_full:H.ident(I.FULL),execution:{cloud_JS_DATA:true,Lean_parser:0,host:0,native:0,provider:0,ref:0}};
}
return reproduceJoin411;

