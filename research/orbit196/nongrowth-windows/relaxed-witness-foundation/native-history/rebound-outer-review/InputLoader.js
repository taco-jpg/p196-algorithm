function loadFoundation177OuterIndependentInput(manifest,baseParts,supplementParts,U){
 "use strict";
 const need=(v,m)=>{if(!v)throw Error("Foundation177 independent source recovery: "+m);};
 const identity=b=>U.rawIdentity(U.utf8Encode(b,33554432));
 need(manifest.schema==="p196-foundation177-outer-independent-input-manifest-v1","manifest schema");
 const baseManifestWrapper=manifest.base_manifest;
 U.assertIdentity(identity(baseManifestWrapper.body),baseManifestWrapper.record,"Complete original author manifest");
 const BM=JSON.parse(baseManifestWrapper.body);
 need(baseParts.length===BM.parts.length&&baseParts.length===11,"Complete11 original source parts");
 let base="";
 for(let i=0;i<baseParts.length;i++){
  const w=baseParts[i];U.assertIdentity(identity(w.body),BM.parts[i].record,"Original source part "+(i+1));
  const p=JSON.parse(w.body);need(p.schema==="p196-foundation177-outer-source-input-part-v1"&&p.index===i+1&&p.total===baseParts.length,"Original source part order");
  need(U.equalLosslessValues(p.whole,BM.whole)&&typeof p.fragment==="string","Original complete source identity");base+=p.fragment;
 }
 U.assertIdentity(identity(base),BM.whole,"Complete original source assembly");
 need(supplementParts.length===manifest.supplement.parts.length,"Complete independent supplement parts");
 let supplement="";
 for(let i=0;i<supplementParts.length;i++){
  const w=supplementParts[i];U.assertIdentity(identity(w.body),manifest.supplement.parts[i].record,"Independent source part "+(i+1));
  const p=JSON.parse(w.body);need(p.schema==="p196-foundation177-outer-independent-supplement-part-v1"&&p.index===i+1&&p.total===supplementParts.length,"Independent part order");
  need(U.equalLosslessValues(p.whole,manifest.supplement.whole)&&typeof p.fragment==="string","Independent supplement identity");supplement+=p.fragment;
 }
 U.assertIdentity(identity(supplement),manifest.supplement.whole,"Complete independent supplement");
 const value=JSON.parse(supplement);need(value.schema==="p196-foundation177-outer-independent-source-input-v1"&&!Object.prototype.hasOwnProperty.call(value,"base_source"),"Supplement only adds reviewed current source data");
 value.base_source=JSON.parse(base);
 U.assertIdentity(identity(JSON.stringify(value,null,2)+"\n"),manifest.complete_input,"Whole independent source input");
 return value;
}
