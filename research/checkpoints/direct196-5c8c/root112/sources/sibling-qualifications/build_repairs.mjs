const pin=new Function(I.integrity+";return pin;")();
const output=[];
for(const item of I.items){
 const s=item.spec, edits=[];
 function transform(oldBody,file){
  if(oldBody.split(s.opener).length!==2)throw Error(s.short+" "+file+" old opener count");
  let selected=oldBody.replace(s.opener,"");
  const operations=[{kind:"remove_parent_open",old:s.opener,new:"",count:1,index_utf16:oldBody.indexOf(s.opener)}];
  for(const name of s.names){
   const rx=new RegExp("\\b"+name+"\\b","g"),count=(selected.match(rx)||[]).length;
   if(count){const q="_root_.Direct196Overflow."+s.parent+"."+name;selected=selected.replace(rx,q);operations.push({kind:"qualify_parent_api",old:name,new:q,count});}
  }
  edits.push({file,original:pin(oldBody),selected:pin(selected),operations});
  return selected;
 }
 const source=transform(item.source,"source"),audit=transform(item.audit,"audit");
 const p=JSON.parse(item.plan),target=p.target||p.targets["P196.Direct196Overflow."+s.module];
 for(const[field,text,file]of[["source",source,s.sourceName],["audit",audit,s.auditName]]){
  const before=target[field],q=pin(text);
  target[field]={...before,bytes:q.bytes,sha256:q.sha256,git_blob:q.blob};
  if("path"in before)target[field].path=I.destination+"/"+s.short+"/selected/"+file;
 }
 const plan=JSON.stringify(p,null,2)+"\n";
 const selectedContracts={schema:"p196.sibling-api-qualification.contract.v1",module:"P196.Direct196Overflow."+s.module,full_theorem_assertions:s.full,definition_signatures:s.predicates,definition_body_assertions:s.predicates,axiom_endpoints:s.full+s.predicates,parent_namespace:"_root_.Direct196Overflow."+s.parent,qualified_parent_apis:s.names,source:pin(source),audit:pin(audit),plan:pin(plan),native_status:"NOT_ATTEMPTED",original_pending_provider_rows:"LITERAL"};
 output.push({spec:s,source,audit,plan,edits,selectedContracts});
}
return output;