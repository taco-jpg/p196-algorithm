function checkSevenRestoration(I,P,v,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),before=I.baseline.value;
 const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
 const eq=(x,y)=>stable(x)===stable(y),ops=[];
 for(const k of new Set([...Object.keys(before),...Object.keys(v)])){
  if(k==="foundation_bundle"){if(!eq(before.foundation_bundle.selected,v.foundation_bundle.selected))ops.push({op:"replace",path:"/foundation_bundle/selected",before:before.foundation_bundle.selected,after:v.foundation_bundle.selected});}
  else if(!eq(before[k],v[k]))ops.push({op:Object.prototype.hasOwnProperty.call(before,k)?"replace":"add",path:"/"+k,...(Object.prototype.hasOwnProperty.call(before,k)?{before:before[k]}:{}),after:v[k]});
 }
 function apply(obj,reverse){const out=clone(obj);for(const op of reverse?[...ops].reverse():ops){const keys=op.path.slice(1).split("/");let parent=out;for(const k of keys.slice(0,-1))parent=parent[k];const k=keys.at(-1);if(reverse&&op.op==="add")delete parent[k];else parent[k]=clone(reverse?op.before:op.after);}return out;}
 const forward=apply(before,false),backward=apply(v,true),beforeText=JSON.stringify(before,null,2)+"\n",backwardText=JSON.stringify(backward,null,2)+"\n",text=JSON.stringify(v,null,2)+"\n";
 const checks=[];
 const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
 check("complete forward reconstruction",eq(forward,v));check("complete inverse values",eq(backward,before));
 check("complete predecessor exact byte inverse",beforeText===I.baseline.text&&backwardText===I.baseline.text);
 for(const k of ["prior_official","official_success_authentication_basis","limits","execution","repository"])check("complete unchanged "+k,eq(v[k],before[k]));
 check("same foundation bundle except selected",eq({...v.foundation_bundle,selected:[]},{...before.foundation_bundle,selected:[]}));
 check("exact CP145 provenance",v.source_checkpoint==="899766f405d1ceacab0b12a82d8a7e372e4e6595"&&I.checkpoint.tree==="5472661eb6a91fd9c7a14cbd7f2fb88a5b1d4506");
 check("only Std2 success appended",eq(v.original_objects.slice(0,-1),P.oldObjects)&&eq(v.original_objects.at(-1),I.appended_std2_row));
 check("Std2 consumer fields exact",eq(v.prior_std2_verification,I.prior_std2_verification));
 check("schema and status exact",v.schema==="p196-clock-boundary-seven-original-import-restoration-v1"&&v.status==="FROZEN_SEVEN_SOURCE_VERIFICATION_WITH_EXACT_ORIGINALS");
 check("scope counts exact",v.subjects.length===7&&v.foundation_bundle.selected.length===50&&v.original_objects.length===37&&Object.keys(v.imports).length===94&&v.subjects.reduce((n,s)=>n+s.axiom_commands.length,0)===16);
 check("no historical official objects selected",v.selected_official_modules.length===0);
 check("only af730 original selected from Std2",eq(v.selected_std2_modules,["P196.W20ScalarT240.ClockZeroThreeRowCellFinite"]));
 check("ready false",v.ready===false&&v.qualification.ready===false);
 check("source peer is not native acceptance",v.subjects.every(s=>s.prior_status==="NOT_INVOKED"&&s.status==="FULL_SOURCE_PEER_PASS_NOT_INVOKED"));
 check("fixed36 fixtures before subjects",v.stage_needs.required_synthetic_cases===36);
 const flatExpected=[...new Map(P.projection.source_reviews.flatMap(r=>[r.review,r.comparison]).map(p=>[p.git_blob,p])).values()];
 check("source_reviews flat pins match unchanged controller API",eq(v.source_reviews,flatExpected)&&v.source_reviews.every(p=>Object.keys(p).sort().join(",")==="bytes,git_blob,sha256"));
 check("complete per-module source peer mapping preserved",eq(v.source_packet.closed_source_reviews,P.projection.source_reviews));
 const unchangedOriginals=[...P.foundation,...P.oldObjects].map(r=>({module:r.module,record_pin:H.pin(JSON.stringify(r,null,2)+"\n"),qualification:r.qualification}));
 return{value:v,text,pin:H.pin(text),inverse:{schema:"p196-clock-boundary-seven-restoration-whole-inverse-v1",baseline:I.baseline.pin,successor:H.pin(text),operation_count:ops.length,operations:ops,whole_forward:true,whole_inverse:true,complete_predecessor_text_restored:true,source_or_payload_actions:0},checks,unchangedOriginals,counts:{checks:checks.length,failed:checks.filter(x=>!x.pass).length,operations:ops.length}};
}
