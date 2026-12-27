function reviewMetadata(I,H){
 const checks=[];function C(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);}
 const same=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const old=I.sources.original.text,cur=I.sources.current.text,A=I.api.value,M=I.helper_map.value,V=I.inverse.value;
 const sources=new Map(Object.values(I.sources).map(s=>[s.pin.git_blob,s]));
 for(const [name,v]of[["API",I.api],["MAP",I.helper_map],["INVERSE",I.inverse]])C("whole:"+name,same(H.pin(v.text),v.pin),v.pin);
 C("two-edits",V.edits.length===2);C("before-pin",same(V.original,I.sources.original.pin));C("after-pin",same(V.current,I.sources.current.pin));
 function apply(text,reverse){for(const e of V.edits.slice().reverse()){const start=reverse?e.new_start:e.old_start,end=reverse?e.new_end:e.old_end,from=reverse?e.new_text:e.old_text,to=reverse?e.old_text:e.new_text;C("edit-span:"+reverse+":"+start,text.slice(start,end)===from);text=text.slice(0,start)+to+text.slice(end);}return text;}
 C("whole-forward",apply(old,false)===cur);C("whole-reverse",apply(cur,true)===old);
 C("ascii-data",/^[\x00-\x7f]*$/.test(old)&&/^[\x00-\x7f]*$/.test(cur));
 let shift=0;for(const[eidx,e]of V.edits.entries()){C("edit-offset:"+eidx,e.new_start===e.old_start+shift&&e.new_end===e.new_start+e.new_text.length);shift+=e.new_text.length-e.old_text.length;}
 C("counts",A.original.length===4&&A.current.length===268&&A.called.length===2);
 const pathPins=new Map(I.author_index.value.files.map(f=>[f.path,f]));
 const currentRecords=new Map();
 for(const[section,records]of[["original",A.original],["current",A.current],["called",A.called]]){
  for(const r of records){const source=sources.get(r.source.git_blob);C("record-source:"+section+":"+r.name,!!source&&same(source.pin,r.source));
   const start=source.text.indexOf(r.full);C("full-span:"+section+":"+r.name,start>=0&&H.utf8(source.text.slice(0,start)).length===r.span.start_byte&&r.span.end_byte-r.span.start_byte===H.utf8(r.full).length);
   C("reconstruction:"+section+":"+r.name,r.type+r.separator+r.body===r.full);
   for(const k of["full","type","body"])C("record-pin:"+section+":"+r.name+":"+k,same(H.pin(r[k]),r[k+"_pin"]));
   const file=pathPins.get(r.source_file);C("path:"+section+":"+r.name,!!file&&same(file,r.source));
   if(section==="current")currentRecords.set(r.name,r);
  }
 }
 for(const r of A.original){const n=currentRecords.get(r.name);C("public-type:"+r.name,r.type===n.type&&r.qualified_name===n.qualified_name&&r.visibility===n.visibility);if(r.name!=="forced24_0Tree")C("public-body:"+r.name,r.full===n.full);}
 const oldBody=A.original.find(r=>r.name==="forced24_0Tree").body,nowBody=currentRecords.get("forced24_0Tree").body,expanded=new Map();
 C("map-264",M.helpers.length===264);
 for(const h of M.helpers){const d=currentRecords.get(h.name);C("helper-record:"+h.name,!!d&&d.visibility==="private"&&h.type==="PrefixTree"&&h.expression===d.body.trim()&&h.full.trimEnd()===d.full);
  C("helper-whole-span:"+h.name,cur.includes(h.full)&&same(h.current_declaration.full_pin,d.full_pin)&&same(h.current_declaration.type_pin,d.type_pin)&&same(h.current_declaration.body_pin,d.body_pin)&&JSON.stringify(h.current_declaration.span)===JSON.stringify(d.span));
  const deps=h.expression.match(/\bforced24_0Piece\d{3}\b/g)??[];
  C("helper-dependencies:"+h.name,JSON.stringify(deps)===JSON.stringify(h.dependencies)&&deps.every(n=>expanded.has(n)));
  const text=h.expression.replace(/\bforced24_0Piece\d{3}\b/g,n=>expanded.get(n));expanded.set(h.name,text);
  const original=oldBody.slice(h.original_body_span.start,h.original_body_span.end);
  C("helper-exact-subtree:"+h.name,text===original&&same(H.pin(original),h.original_subtree_pin));
  C("helper-node-count:"+h.name,(h.expression.match(/\.node\b/g)??[]).length===h.local_constructor_count&&(text.match(/\.node\b/g)??[]).length===h.original_node_count&&h.local_constructor_count<=31);
 }
 const whole=nowBody.replace(/\bforced24_0Piece\d{3}\b/g,n=>{if(!expanded.has(n))throw Error("missing helper");return expanded.get(n);});
 C("full-body-with-whitespace",whole===oldBody);
 for(const[k,p]of[["map-expanded",M.expanded_root_body],["map-original",M.original_root_body],["inverse-expanded",V.expanded_root_body],["inverse-original",V.original_root_body]])C(k,same(H.pin(whole),p));
 C("row-pin",same(M.rows_pin,I.structural.rows.forced24_0Tree.ordered_rows));
 C("local-root",M.top_local_constructors===7&&M.original_nodes===4504);
 return{schema:"p196-head13-data-factor-api-inverse-independent-v1",checks,passed:checks.length,failed:[],all_full_api_records:274,exact_helper_maps:264,whole_inverse_regions:2,status:"SOURCE_API_INVERSE_CLOSED_NATIVE_PENDING",physical_predicate_calls:0,native_calls:0};
}
