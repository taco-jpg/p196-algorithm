"use strict";
function run(B,H) {
 const ids={source:"7dd342ca6c84a6b49d5ad4ed903a4cf2f048ed5a",api:"5c0d196f3908686df227517123771de1010a50c5",contracts:"c3ece121ae6ece4d79fdf29c21553fb8f8239113",public:"aacf0af8c52da888f01c90651548446903513abd",full:"90718bebc431eb9f78afc10b2dc67413ee8175cb",parentFull:"9b0e2357041fc7a082e02e4245549fdf79ba655b",delta:"f80e0307dd416fe5c16ae5020bc58cfd51964ed2",oldApi:"fef0deb497a05f1fdf81d8e12db80c6e6a4275df",oldContracts:"52c3849d1fab36b21b637974c5c62d5f6d0c8d7a",oldFull:"040f39a75c6cede0bae3d131b09e60b9a2d3b3cb",inverse:"45dda96d52ff1cc39c0ed509d59511c44108b42c"};
 const C=[],check=(id,ok,detail)=>{C.push(ok?{id,ok:true}:{id,ok:false,detail});},same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),norm=s=>s.replace(/\s+/g," ").trim();
 function mask(s){let out=s.split(""),block=0,line=false,str=false;for(let i=0;i<s.length;i++){if(line){if(s[i]==="\n")line=false;else out[i]=" ";continue;}if(block){if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";block++;i++;}else if(s.slice(i,i+2)==="-/"){out[i]=out[i+1]=" ";block--;i++;}else if(s[i]!=="\n")out[i]=" ";continue;}if(str){if(s[i]==="\\"&&i+1<s.length){out[i]=out[i+1]=" ";i++;continue;}if(s[i]==='"')str=false;if(s[i]!=="\n")out[i]=" ";continue;}if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";block=1;i++;}else if(s.slice(i,i+2)==="--"){out[i]=out[i+1]=" ";line=true;i++;}else if(s[i]==='"'){out[i]=" ";str=true;}}if(block||str)throw Error("unclosed masked content");return out.join("");}
 function top(s,token){s=mask(s);let d=0;for(let i=0;i<=s.length-token.length;i++){if(d===0&&s.slice(i,i+token.length)===token)return i;if("([{⟨".includes(s[i]))d++;else if(")]}⟩".includes(s[i]))d--;}return -1;}
 function parsedHeader(h){const m=h.match(/^(?:(?:private|protected|noncomputable|unsafe)\s+)*(def|theorem|lemma|structure|class|inductive|abbrev|opaque)\s+([A-Za-z0-9_'.]+)\s*/);if(!m)throw Error("header start");const rest=h.slice(m[0].length);let pos=0,end=0,args=[];while(pos<rest.length){while(/\s/.test(rest[pos]||""))pos++;if(!"([{".includes(rest[pos]||"\0"))break;let a=pos,d=0;do{if("([{".includes(rest[pos]))d++;else if(")]}".includes(rest[pos]))d--;pos++;}while(pos<rest.length&&d);if(d)throw Error("binder close");const inner=rest.slice(a+1,pos-1),colon=top(inner,":");if(colon<0)throw Error("binder colon");args.push(...inner.slice(0,colon).trim().split(/\s+/));end=pos;}while(/\s/.test(rest[pos]||""))pos++;if(rest[pos]!==":")throw Error("result colon");return {kind:m[1],name:m[2],binders:rest.slice(0,end).trim(),args,type:rest.slice(pos+1).trim()};}
 function scopeAt(s,off){const stack=[];for(const m of mask(s.slice(0,off)).matchAll(/^(namespace|section|end)(?:[ \t]+([^\n]+))?[ \t]*$/gm)){if(m[1]==="end")stack.pop();else stack.push({kind:m[1],name:(m[2]||"").trim()});}return stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");}
 function blocks(s){const ms=mask(s),starts=[...ms.matchAll(/^example\b/gm)].map(m=>m.index),out=[];for(let j=0;j<starts.length;j++){let raw=s.slice(starts[j],j+1<starts.length?starts[j+1]:s.length),masked=mask(raw),stop=masked.search(/^(?:#print|open |set_option |namespace |end |import )/m);if(stop>=0)raw=raw.slice(0,stop);raw=raw.trimEnd();const p=top(raw,":=");if(p<0)throw Error("example delimiter");const h=parsedHeader("theorem EX "+raw.slice(7,p).trim());out.push({raw,binders:h.binders,args:h.args,type:h.type,proof:raw.slice(p+2).trim()});}return out;}
 function queries(s){return [...mask(s).matchAll(/^#print axioms (\S+)[ \t]*$/gm)].map(m=>m[1]);}
 const A=JSON.parse(B[ids.api]),K=JSON.parse(B[ids.contracts]),R=JSON.parse(B[ids.delta]),I=JSON.parse(B[ids.inverse]),S=B[ids.source],records=[...A.declarations,...K.records],byQ=Object.fromEntries(records.map(r=>[r.qualified,r]));
 for(const [name,pin] of Object.entries(ids))check("identity/"+name,H.ident(B[pin]).git_blob===pin);
 check("selected/api-source",A.source.git_blob===ids.source);check("selected/api-contracts",A.used_contracts.git_blob===ids.contracts);check("selected/api-full",A.full.git_blob===ids.full);check("selected/api-public",A.public.git_blob===ids.public);
 check("scope/own7",A.declarations.length===7);check("scope/used40",K.records.length===40);check("scope/owners9",new Set(K.records.map(r=>r.owner.git_blob)).size===9);
 for(const r of records){const pin=typeof r.owner==="string"?r.owner:r.owner.git_blob,s=B[pin],h=parsedHeader(r.header),tag="record/"+r.qualified;
  check(tag+"/owner",H.ident(s).git_blob===pin);
  check(tag+"/literal-offset",s.slice(r.offset,r.offset+r.declaration.length)===r.declaration);
  check(tag+"/qualified",scopeAt(s,r.offset)+"."+r.name===r.qualified,{scope:scopeAt(s,r.offset),qualified:r.qualified});
  check(tag+"/header",r.declaration.startsWith(r.header));
  check(tag+"/parsed-type",h.type===r.type);
  check(tag+"/binders",h.binders===r.binders);
  check(tag+"/arguments",same(h.args,r.args)&&r.arity===h.args.length);
  check(tag+"/kind-name",h.kind===r.kind&&h.name===r.name);
  const tail=r.declaration.slice(r.header.length).trim();
  check(tag+"/complete-body",r.body===null?tail.startsWith("where")||tail.startsWith("|"):tail.startsWith(":=")&&tail.slice(2).trim()===r.body);
  check(tag+"/no-following-command",!r.body||!/^((private|protected)\s+)?(instance|def|theorem|lemma|structure|namespace|end|open|set_option)\b/m.test(mask(r.body)));
 }
 const oldK=JSON.parse(B[ids.oldContracts]),oldA=JSON.parse(B[ids.oldApi]),newK=JSON.parse(JSON.stringify(oldK)),newA=JSON.parse(JSON.stringify(oldA));
 let forward=B[ids.oldFull],reverse=B[ids.full];
 for(const ch of R.changes){const qi=ch.qualified,k=oldK.records.findIndex(r=>r.qualified===qi),tag="repair/"+qi;
  check(tag+"/old-record",same(oldK.records[k],ch.before_record));check(tag+"/new-record",same(K.records[k],ch.after_record));
  check(tag+"/one-old-span",forward.split(ch.before_assertion).length===2);check(tag+"/one-new-span",reverse.split(ch.after_assertion).length===2);
  forward=forward.replace(ch.before_assertion,ch.after_assertion);reverse=reverse.replace(ch.after_assertion,ch.before_assertion);newK.records[k]=ch.after_record;
  check(tag+"/only-body-declaration",Object.keys(ch.before_record).filter(k=>!same(ch.before_record[k],ch.after_record[k])).sort().join(",")==="body,declaration");
 }
 newA.used_contracts=R.selected.contracts;newA.full=R.selected.full;
 check("repair/full-forward",forward===B[ids.full]);check("repair/full-reverse",reverse===B[ids.oldFull]);check("repair/only-two-contracts",same(newK,K));check("repair/only-api-references",same(newA,A));
 const pubRecords=A.declarations.filter(r=>!r.declaration.startsWith("private ")),parentBlocks=blocks(B[ids.parentFull]),parentQueries=queries(B[ids.parentFull]),excluded=new Set(parentQueries),extras=K.records.filter(r=>!r.declaration.startsWith("private ")&&!excluded.has(r.qualified));
 const expectedFull=[...parentQueries,...extras.map(r=>r.qualified),...pubRecords.map(r=>r.qualified)];
 const auditResults={};
 for(const [label,pin,expected,count,args,bodies] of [["public",ids.public,pubRecords.map(r=>r.qualified),6,32,3],["full",ids.full,expectedFull,45,235,29]]){
  const s=B[pin],m=mask(s),bs=blocks(s),qs=queries(s);auditResults[label]={declarations:bs.length,arguments:bs.reduce((a,x)=>a+x.args.length,0),queries:qs.length};
  check(label+"/query-order",same(qs,expected));check(label+"/count",bs.length===count&&qs.length===count);check(label+"/argument-count",auditResults[label].arguments===args);
  const firstCommand=[...m.matchAll(/^(?!import\b)(namespace|open|set_option|example)\b/gm)][0]?.index??s.length;
  check(label+"/leading-imports-only",[...m.matchAll(/^import\b/gm)].every(x=>x.index<firstCommand));
  check(label+"/options",s.indexOf("set_option autoImplicit false")<s.indexOf("example")&&s.indexOf("set_option Elab.async false")<s.indexOf("example"));
  check(label+"/own-namespace-open",s.includes("open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages\n"));
  for(let j=0;j<bs.length;j++){const b=bs[j],q=qs[j],r=byQ[q],tag=label+"/"+q;
   check(tag+"/complete-owner",!!r);if(!r)continue;
   if(q==="DecimalDigits.carry"||q==="Lychrel196.orbit"){check(tag+"/recursive-equation",b.proof==="by\n  cases i <;> rfl"&&b.type.includes("match i with"));continue;}
   if(r.kind==="structure"){check(tag+"/constructor",b.proof==="by\n  exact ⟨width, columns, carry_bounds, digits⟩"&&b.args.length===8&&b.type==="SameIncomingDigits w z K R");continue;}
   check(tag+"/binders",norm(b.binders)===norm(r.binders));
   if(r.kind==="def"){const relation=r.type==="Prop"?"↔":"=";check(tag+"/full-body",norm(b.type)===norm(q+" "+r.args.join(" ")+" "+relation+" ("+r.body+")"));check(tag+"/body-proof",["Iff.rfl","by\n  exact Iff.rfl","rfl","by\n  rfl","by\n  exact rfl"].includes(b.proof));}
   else {check(tag+"/complete-type",norm(b.type)===norm(r.type));check(tag+"/all-arguments",norm(b.proof)===norm("by exact "+q+" "+r.args.join(" ")));}
  }
  const nbody=bs.filter(b=>/^(?:Iff\.rfl|rfl|by\s+(?:exact\s+)?(?:Iff\.rfl|rfl)|by\s+cases i <;> rfl|by\s+exact ⟨width, columns, carry_bounds, digits⟩)$/.test(b.proof)).length;
  check(label+"/complete-body-count",nbody===bodies,{actual:nbody,expected:bodies});auditResults[label].bodies=nbody;
 }
 check("parent/full-literal",B[ids.full].includes(B[ids.parentFull]));
 check("parent/eight-assertions",parentBlocks.length===8&&parentQueries.length===8);
 const child=A.declarations.find(r=>r.name==="first_hit_start_selector_images"),parent=K.records.find(r=>r.name==="first_hit_two_source_returns");
 check("same7/literal-binders",child.binders===parent.binders);check("same7/whole-parent-first",child.type==="("+parent.type+") ∧ Compatible349SelectorEntryCases t L d");check("same7/one-parent-call",child.body.split("first_hit_two_source_returns t L d ht hcan hfirst hpal").length===2);
 const ownHead=A.declarations.find(r=>r.name==="HeadThirteen349SelectorAncestry"),oldHead=K.records.find(r=>r.name==="HeadThirteen349ReturnAncestry");
 check("same-head/exact-extension",ownHead.declaration===I.head_extension.prefix+I.head_extension.suffix);
 check("same-head/inverse",I.head_extension.prefix.replace("HeadThirteen349SelectorAncestry","HeadThirteen349ReturnAncestry")===oldHead.declaration);
 const ownCase=A.declarations.find(r=>r.name==="Compatible349SelectorEntryCases"),oldCase=K.records.find(r=>r.name==="Compatible349ReturnEntryCases");
 check("same-case/literal-before",I.case_adapter.before===oldCase.declaration);check("same-case/literal-after",I.case_adapter.after===ownCase.declaration);
 const donor=K.records.find(r=>r.name==="three_map"),copied=A.declarations.find(r=>r.name==="three_map");check("literal/private-three-map",donor.declaration===copied.declaration);
 check("source/no-placeholder-admission",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(mask(S).replace(/^#print axioms.*$/gm,"")));
 const oldReport=JSON.parse(B["9d2d85b6aeee016684b58521f736f7986f80efe8"]);check("history/old893-only",oldReport.total===893&&oldReport.passed===893&&oldReport.failed===0);
 check("history/two-findings",R.finding==="ab6e34f4b8fbf06c48fc6ee114c1b64576752a70"&&R.finding_addendum==="e4b4ee5f1c6339d9368c2b84f6d2ffb2661e6fa0");
 return {schema:"R295_SELECTOR_FOCUSED_SOURCE_DATA_REVIEW_V1",status:"SOURCE_DATA_ONLY_NOT_PROOF_EXECUTION",source:ids.source,selected_api:ids.api,selected_full:ids.full,total:C.length,passed:C.filter(c=>c.ok).length,failed:C.filter(c=>!c.ok).length,failures:C.filter(c=>!c.ok),audit_inventory:auditResults,records:{own:7,used:40,total:47,used_owners:9},author_reports:"Read and identity-bound as historical evidence; neither author checker was replayed.",checks:C,execution:{lean:0,native:0,host:0,provider:0,author_checker_replay:0,runtime_log_object_replay:0,enumeration:0,ref:0,branch:0}};
}
return run;