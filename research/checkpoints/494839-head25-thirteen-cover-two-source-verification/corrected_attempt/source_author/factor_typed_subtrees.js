function factorHead13Data(source,originalApi,H){
 const started=Date.now(),oldPin=H.pin(source),limit=32;
 function req(ok,label){if(!ok)throw Error(label);}
 req(oldPin.git_blob==="aae0c901180388357bd8b121e9a3e6ca0e0172a5","exact original");
 const decl=originalApi.find(x=>x.name==="forced24_0Tree"),body=decl.body;
 req(decl.type==="def forced24_0Tree : PrefixTree "&&source.includes(decl.full),"public declaration");
 const tokens=[];let p=0;
 while(p<body.length){
  const w=/^\s+/.exec(body.slice(p));if(w){p+=w[0].length;continue;}
  const m=/^(?:\.node|\.empty|\(|\)|\[[0-9,\s]*\])/.exec(body.slice(p));req(m,"literal grammar");
  tokens.push({text:m[0],start:p,end:p+m[0].length});p+=m[0].length;req(tokens.length<=100000,"token bound");
 }
 let ti=0;
 function parse(){
  const tok=tokens[ti++];req(tok,"unexpected EOF");
  if(tok.text===".empty")return{kind:"empty",start:tok.start,end:tok.end,nodes:0,rows:[]};
  if(tok.text==="("){const n=parse(),end=tokens[ti++];req(end?.text===")","closing parenthesis");n.start=tok.start;n.end=end.end;return n;}
  req(tok.text===".node","constructor");const left=parse(),row=tokens[ti++];req(row?.text.startsWith("["),"row literal");
  const values=JSON.parse(row.text);req(values.length===15&&values.every(x=>Number.isInteger(x)&&x>=0&&x<=18),"exact coefficient domain");
  const right=parse();return{kind:"node",start:tok.start,end:right.end,left,right,row_text:row.text,row:values,nodes:left.nodes+right.nodes+1,rows:left.rows.concat([values],right.rows)};
 }
 const root=parse();req(ti===tokens.length&&root.nodes===4504,"whole4504 tree");
 const helpers=[];
 function freeze(item){
  const name="forced24_0Piece"+String(helpers.length).padStart(3,"0");
  req(!source.includes(name),"fresh private name");
  const full="private def "+name+" : PrefixTree :=\n  "+item.expr+"\n\n";
  helpers.push({name,type:"PrefixTree",full,expression:item.expr,local_constructor_count:item.local,original_body_span:{start: item.node.start,end:item.node.end},original_subtree_pin:H.pin(body.slice(item.node.start,item.node.end)),original_node_count:item.node.nodes});
  req(helpers.length<=1024,"helper bound");
  return{...item,expr:name,local:0};
 }
 function combine(n,l,r){return body.slice(n.start,n.left.start)+l+body.slice(n.left.end,n.right.start)+r+body.slice(n.right.end,n.end);}
 function build(n){
  if(n.kind==="empty")return{node:n,expr:body.slice(n.start,n.end),local:0};
  let left=build(n.left),right=build(n.right);
  if(left.local+right.local+1>limit){if(left.local)left=freeze(left);if(right.local)right=freeze(right);}
  const expr=combine(n,left.expr,right.expr),local=left.local+right.local+1;req(local<=limit,"typed command bound");
  return{node:n,expr,local};
 }
 const top=build(root),privateBlock=helpers.map(x=>x.full).join(""),newBody=body.slice(0,root.start)+top.expr+body.slice(root.end);
 const declarationStart=source.indexOf(decl.full);req(declarationStart>=0&&source.indexOf(decl.full,declarationStart+1)<0,"unique declaration");
 const bodyStart=declarationStart+decl.type.length+decl.separator.length;
 const edits=[{old_start:declarationStart,old_end:declarationStart,old_text:"",new_text:privateBlock},{old_start:bodyStart,old_end:bodyStart+body.length,old_text:body,new_text:newBody}];
 let shift=0;for(const e of edits){e.new_start=e.old_start+shift;e.new_end=e.new_start+e.new_text.length;shift+=e.new_text.length-e.old_text.length;}
 function apply(text,es,reverse){
  for(const e of es.slice().reverse()){const start=reverse?e.new_start:e.old_start,end=reverse?e.new_end:e.old_end,expected=reverse?e.new_text:e.old_text,replacement=reverse?e.old_text:e.new_text;req(text.slice(start,end)===expected,"exact edit");text=text.slice(0,start)+replacement+text.slice(end);}return text;
 }
 const current=apply(source,edits,false);req(apply(current,edits,true)===source,"whole reverse");
 const expanded=new Map();
 for(const h of helpers){
  const value=h.expression.replace(/\bforced24_0Piece\d+\b/g,name=>{req(expanded.has(name),"acyclic dependency");return expanded.get(name);});
  req(value===body.slice(h.original_body_span.start,h.original_body_span.end),"exact original subtree expansion");expanded.set(h.name,value);
 }
 const expandedTop=newBody.replace(/\bforced24_0Piece\d+\b/g,name=>{req(expanded.has(name),"root reference");return expanded.get(name);});
 req(expandedTop===body,"exact root expression expansion");
 for(const d of originalApi.filter(x=>x.name!=="forced24_0Tree"))req(current.includes(d.full),"unchanged other public declaration "+d.name);
 req(H.utf8(current).length<=1024*1024,"source output bound");req(Date.now()-started<=20000,"source factoring deadline");
 return{schema:"p196-head13-typed-subtree-source-repair-v1",status:"SOURCE_REPAIR_AUTHORED_NATIVE_NOT_INVOKED",original:oldPin,current:{text:current,pin:H.pin(current)},edits,helpers,top_local_constructor_count:top.local,original_tree_nodes:root.nodes,rows_pin:H.pin(JSON.stringify(root.rows)+"\n"),public_types:originalApi.map(d=>({name:d.name,type:d.type,type_pin:d.type_pin})),other_three_declarations_unchanged:true,expanded_root_body_pin:H.pin(expandedTop),original_root_body_pin:H.pin(body),whole_forward_exact:true,whole_inverse_exact:true,elapsed_ms:Date.now()-started,limits:{local_tree_constructors:limit,helpers:1024,source_bytes:1048576,wall_ms:20000},qualification:"Exact source-expression factoring only. No transition, guard, classifier, finite proof, original query, native process, heartbeat increase, or runtime-limit change."};
}
