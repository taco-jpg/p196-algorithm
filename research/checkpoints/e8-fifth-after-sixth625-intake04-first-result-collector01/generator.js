(function(X,plan,G,parse){
 const out={publisher:X.publisher,workflow:X.workflow},groups=[],checks=[];
 const check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const positions=(s,q)=>{const a=[];for(let i=0;(i=s.indexOf(q,i))>=0;i+=q.length)a.push(i);return a;};
 for(const e of plan){
  const s=out[e.target],pp=G.textPin(out.publisher),to=e.to??e.derive_to.replace("{publisher.bytes}",String(pp.bytes)).replace("{publisher.sha256}",pp.sha256);
  const ix=positions(s,e.from);check("count "+e.label,ix.length===e.count);
  let t=s;const spans=ix.map((i,k)=>({before_start_utf16:i,after_start_utf16:i+k*(to.length-e.from.length)}));
  for(const i of [...ix].reverse())t=t.slice(0,i)+to+t.slice(i+e.from.length);
  groups.push({...e,to,spans,before:G.textPin(s),after:G.textPin(t)});out[e.target]=t;
 }
 const rev={...out};for(const e of [...groups].reverse()){
  check("reverse stage "+e.label,G.textPin(rev[e.target]).git_blob===e.after.git_blob);
  for(const x of [...e.spans].reverse()){const i=x.after_start_utf16,t=rev[e.target];check("reverse span "+e.label+" "+i,t.slice(i,i+e.to.length)===e.to);rev[e.target]=t.slice(0,i)+e.from+t.slice(i+e.to.length);}
  check("reverse prior "+e.label,G.textPin(rev[e.target]).git_blob===e.before.git_blob);
 }
 check("publisher whole inverse",rev.publisher===X.publisher);check("workflow whole inverse",rev.workflow===X.workflow);
 const b=parse(X.publisher,G),n=parse(out.publisher,G),all=z=>[...z.top_level,...z.nested].sort((a,b)=>a.definition_start_utf16-b.definition_start_utf16),bb=all(b),nn=all(n),changed=["inspect_packed_member","main"];
 check("fifteen full declarations",bb.length===15&&nn.length===15);
 const comparisons=bb.map((d,i)=>{
  const t=nn[i];check("same header "+d.name,d.kind===t.kind&&d.name===t.name&&d.header===t.header);
  const exact=d.definition===t.definition;if(!changed.includes(d.name))check("same full body "+d.name,exact);
  return{name:d.name,kind:d.kind,header_exact:d.header===t.header,definition_exact:exact,baseline:d.definition_pin,current:t.definition_pin};
 });
 check("twelve unchanged function bodies",comparisons.filter(x=>x.kind==="def"&&x.definition_exact).length===12);
 check("five unchanged nested bodies",b.nested.length===5&&b.nested.every((d,i)=>d.definition===n.nested[i].definition));
 const mainloop=s=>s.slice(s.indexOf("        for aid in ("),s.indexOf("        flush()\n        STATE.update(status="));
 const loops={baseline:{body:mainloop(X.publisher)},current:{body:mainloop(out.publisher)}};
 for(const k of ["baseline","current"]){loops[k].pin=G.textPin(loops[k].body);check("archive full loop retained "+k,loops[k].body.length>6000);}
 check("only expected changed functions",comparisons.filter(x=>!x.definition_exact).map(x=>x.name).join(",")==="inspect_packed_member,main");
 return{publisher:out.publisher,workflow:out.workflow,inverse:{schema:"p196.e8.fifth-intake04-large-collector.complete-positioned-inverse.v1",baseline:{publisher:G.textPin(X.publisher),workflow:G.textPin(X.workflow)},current:{publisher:G.textPin(out.publisher),workflow:G.textPin(out.workflow)},groups,poststage:null},api:{schema:"p196.e8.fifth-intake04-large-collector.complete-api.v1",baseline:b,current:n,comparisons,declaration_headers:15,unchanged_complete_functions:12,unchanged_class:true,unchanged_nested:5,changed_functions_fixed_literals:changed,archive_loops:loops,full_algorithms_preserved_by_complete_inverse:true,runtime_python_executed:false},checks};
})