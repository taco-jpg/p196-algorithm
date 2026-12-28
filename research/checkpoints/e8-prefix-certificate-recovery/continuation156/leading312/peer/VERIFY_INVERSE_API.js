function independentLeading312InverseAPI(by,H,G){
 const checks=[],failures=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const J=r=>JSON.parse(by[r].text),A=J("api"),I=J("inverse"),P=J("packet");
 function C(name,pass,detail={}){const x={name,pass:!!pass,...detail};checks.push(x);if(!pass)failures.push(x);}
 function pin(text,p,name){const x=G.textPin(text);for(const k of ["git_blob","sha256","bytes"])C(name+"."+k,x[k]===p[k],{expected:p[k],actual:x[k]});}
 const expected={wrapper:9,packer:1,restore:1,assembler:11,diagnostic:1,workflow:18},derivations={};
 for(const [role,n]of Object.entries(expected)){
  const b=I.controls[role],old=by["baseline."+role].text,now=by["current."+role].text;
  pin(old,b.before,role+".before");pin(now,b.after,role+".after");pin(now,A.current[role],role+".API");
  C(role+".group_count",b.groups.length===n);let t=old;const stages=[];
  for(const [i,g]of b.groups.entries()){
   const offsets=[];let at=0;while((at=t.indexOf(g.before,at))>=0){offsets.push(at);at+=g.before.length;}
   C(role+"."+i+".count",offsets.length===g.count);C(role+"."+i+".positions",eq(offsets,g.before_positions_utf16));
   pin(t,g.before_stage_pin,role+"."+i+".before_stage");const start=t;
   for(const p of [...offsets].reverse())t=t.slice(0,p)+g.after+t.slice(p+g.before.length);
   pin(t,g.after_stage_pin,role+"."+i+".after_stage");
   stages.push({start,g,newOffsets:offsets.map((p,j)=>p+j*(g.after.length-g.before.length))});
  }
  C(role+".whole_forward",t===now);
  for(const s of [...stages].reverse()){
   for(const p of [...s.newOffsets].reverse()){C(role+".reverse."+s.g.label+"."+p,t.slice(p,p+s.g.after.length)===s.g.after);t=t.slice(0,p)+s.g.before+t.slice(p+s.g.after.length);}
   C(role+".reverse_stage."+s.g.label,t===s.start);
  }
  C(role+".whole_reverse",t===old);derivations[role]={groups:n,regions:b.groups.reduce((n,g)=>n+g.count,0)};
 }
 const oi=I.controls.outer,old=J("baseline.outer"),now=J("current.outer");let o=J("baseline.outer");
 pin(by["baseline.outer"].text,oi.before,"outer.before");pin(by["current.outer"].text,oi.after,"outer.after");
 const changed=[...new Set([...Object.keys(old),...Object.keys(now)])].filter(k=>!eq(old[k],now[k]));
 C("outer.ten_roots",oi.root_groups.length===10);C("outer.complete_roots",eq(changed.slice().sort(),oi.root_groups.map(g=>g.key).sort()));
 for(const g of oi.root_groups){C("outer.before."+g.key,eq(o[g.key],g.before));o[g.key]=g.after;}
 C("outer.exact_forward",JSON.stringify(o,null,2)+"\n"===by["current.outer"].text);
 for(const g of [...oi.root_groups].reverse()){C("outer.after."+g.key,eq(o[g.key],g.after));o[g.key]=g.before;}
 C("outer.exact_reverse",JSON.stringify(o,null,2)+"\n"===by["baseline.outer"].text);
 function decls(t){
  const starts=[...t.matchAll(/^def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)],footer=t.search(/^if __name__\s*==/m);
  return starts.map((m,i)=>{
   const start=m.index,end=i+1<starts.length?starts[i+1].index:footer>=start?footer:t.length;
   let quote="",escaped=false,depth=0,he=-1;
   for(let j=start;j<end;j++){const c=t[j];if(quote){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c===quote)quote="";continue;}
    if(c==="'"||c==='"')quote=c;else if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(c===":"&&depth===0){he=j+1;break;}}
   if(he<0)throw Error("Header colon missing");
   return{name:m[1],start_utf16:start,end_utf16:end,header_end_utf16:he,header:t.slice(start,he),complete_definition:t.slice(start,end)};
  });
 }
 let total=0,unchanged=0;const changedDefs=[];
 for(const g of A.groups){
  for(const side of ["before","after"]){
   const raw=by[(side==="before"?"baseline.":"current.")+g.role].text,ds=decls(raw),p="API."+g.role+"."+side;
   pin(raw,g[side+"_source"],p+".source");C(p+".count",ds.length===g.declarations.length);
   C(p+".prefix",raw.slice(0,ds[0].start_utf16)===g[side+"_prefix"]);pin(g[side+"_prefix"],g[side+"_prefix_pin"],p+".prefix_pin");
   C(p+".footer",raw.slice(ds.at(-1).end_utf16)===g[side+"_footer"]);
   for(const [i,r]of g.declarations.entries()){
    const d=r[side],e=ds[i],n=p+"."+r.name;
    C(n+".name",r.name===e.name&&d.name===e.name);
    C(n+".range",d.start_utf16===e.start_utf16&&d.end_utf16===e.end_utf16);
    C(n+".header_containment",d.start_utf16<=d.header_end_utf16&&d.header_end_utf16<=d.end_utf16);
    C(n+".header_end",d.header_end_utf16===e.header_end_utf16);
    C(n+".header",raw.slice(d.start_utf16,d.header_end_utf16)===d.header&&d.header===e.header);
    C(n+".body",raw.slice(d.start_utf16,d.end_utf16)===d.complete_definition&&d.complete_definition===e.complete_definition);
    pin(d.header,d.header_pin,n+".header_pin");pin(d.complete_definition,d.definition_pin,n+".body_pin");
   }
  }
  C("API."+g.role+".footer_unchanged",g.before_footer===g.after_footer&&g.footer_unchanged===true);
  for(const d of g.declarations){const same=d.before.complete_definition===d.after.complete_definition;total++;if(same)unchanged++;else changedDefs.push(g.role+"."+d.name);
   C("API."+g.role+"."+d.name+".body_flag",d.whole_unchanged===same);C("API."+g.role+"."+d.name+".header_flag",d.header_unchanged===true&&d.before.header===d.after.header);}
 }
 C("API.count65",total===65&&A.function_count===65);C("API.whole59",unchanged===59&&A.whole_unchanged===59);
 C("API.changed_set",eq(changedDefs,A.changed_definitions)&&eq(changedDefs,["wrapper.common","wrapper.restore","wrapper.gate","wrapper.package","assembler.main","diagnostic.main"]));
 for(const [i,b]of A.workflow_python_blocks.entries())for(const side of ["before","after"]){
  const d=b[side],raw=by[(side==="before"?"baseline.":"current.")+"workflow"].text;
  C("inline."+i+"."+side+".slice",raw.slice(d.start_utf16,d.end_utf16)===d.text);pin(d.text,d.pin,"inline."+i+"."+side+".pin");
  C("inline."+i+"."+side+".status",b.whole_unchanged===(b.before.text===b.after.text));
 }
 for(const d of A.fixed_helper_supplier_spans){const raw=by["input.validator"].text,e=decls(raw).find(x=>x.name===d.name),n="supplier."+d.name;
  pin(raw,d.source,n+".source");C(n+".present",!!e);for(const k of ["start_utf16","end_utf16","header_end_utf16","header","complete_definition"])C(n+"."+k,d[k]===e[k]);
  C(n+".containment",d.start_utf16<=d.header_end_utf16&&d.header_end_utf16<=d.end_utf16);pin(d.header,d.header_pin,n+".header_pin");pin(d.complete_definition,d.definition_pin,n+".body_pin");}
 C("packet.API",P.full_control_API.git_blob===by.api.pin.git_blob);C("packet.inverse",P.exact_inverse.git_blob===by.inverse.pin.git_blob);
 C("source_math_reused",A.source_mathematics_re_reviewed===false);C("native_null",A.actual_native_result===null&&A.new_source_compiled===false);
 return{schema:"p196.leading312-native01-independent-inverse-api-checks.v1",status:failures.length?"BLOCKED":"PASS",checks,failures,summary:{total:checks.length,functions:total,whole_unchanged:unchanged,changed_definitions:changedDefs,derivations,outer_roots:changed}};
}
