function declarations(body){
 const m=[...body.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z0-9_]+)/gm)];
 return m.map((x,i)=>{let s=body.slice(x.index,i+1<m.length?m[i+1].index:body.length);
 s=s.split(/\n(?:\/--|\/-!|end |#print )/)[0].trimEnd();
 return {name:x[3],private:!!x[1],kind:x[2],text:s};});
}
function extract(body,audit,moduleName){
 const out={endpoints:[],full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{}};
 const publicMatches=[...body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)];
 const examples=[...audit.matchAll(/^example\b/gm)];
 if(publicMatches.length!==examples.length)throw Error("Public/example count mismatch");
 publicMatches.forEach((m,i)=>{
  const name=moduleName+"."+m[1],raw=body.slice(m.index+m[0].length,body.indexOf(":=",m.index));
  const em=examples[i],eraw=audit.slice(em.index+em[0].length,audit.indexOf(":=",em.index));
  const eb=audit.slice(audit.indexOf(":=",em.index),i+1<examples.length?examples[i+1].index:audit.indexOf("#print",em.index));
  const call=eb.match(/\bexact\s+([A-Za-z0-9_.]+)\s+([^\n]+)/);
  const args=[...raw.matchAll(/\(([A-Za-z0-9_ ]+)\s*:/g)].flatMap(v=>v[1].trim().split(/\s+/));
  out.endpoints.push(name);out.raw_public_types[name]=raw;out.raw_expanded_types[name]=eraw;
  out.full_public_types[name]=raw.trim();out.full_expanded_types[name]=eraw.trim();
  out.argument_order[name]=args;out.explicit_argument_counts[name]=args.length;
  out.calls[name]=call?{name:call[1],args:call[2].trim().split(/\s+/)}:null;
 });return out;
}

function run(records,H){
 const by=Object.fromEntries(records.map(r=>[r.role,r])),checks=[];
 const ck=(id,ok)=>checks.push({id,ok:!!ok});
 const body=k=>{if(!by[k]?.complete)throw Error("Missing whole input "+k);return by[k].content;};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const r of records)ck("pin:"+r.role,eq(H(r.content),r.pin));
 const old=body("old-source"),src=body("source"),aud=body("audit"),api=JSON.parse(body("api")),oldApi=JSON.parse(body("old-api")),delta=JSON.parse(body("delta")),inv=JSON.parse(body("invariance")),status=JSON.parse(body("status")),binding=JSON.parse(body("binding"));
 ck("one-exact-frame",delta.frames.length===1&&delta.frames[0].occurrences===1);
 const f=delta.frames[0];
 ck("old-unique",old.split(f.old).length===2);
 ck("new-unique",src.split(f.new).length===2);
 ck("forward",old.replace(f.old,f.new)===src);
 ck("inverse",src.replace(f.new,f.old)===old);
 ck("ten-byte-deletion",H(src).bytes===H(old).bytes-10&&delta.byte_delta===-10);
 ck("audit-copy-literal",body("audit-copy")===aud);
 ck("original-audit-authority",api.audit_origin===by.audit.ref&&api.audit.commit===by.audit.ref&&api.audit.path===by.audit.path);
 ck("new-source-authority",api.source_origin===by.source.ref&&api.source.commit===by.source.ref&&api.source.path===by.source.path);
 ck("current-source-pin",api.source.git_blob===H(src).git_blob&&api.source.bytes===H(src).bytes&&api.source.sha256===H(src).sha256);
 ck("original-audit-pin",api.audit.git_blob===H(aud).git_blob&&api.audit.bytes===H(aud).bytes&&api.audit.sha256===H(aud).sha256);
 const a=declarations(old),b=declarations(src);
 ck("declaration-count",a.length===31&&b.length===31&&inv.declaration_count===31);
 ck("one-private-body-only",a.filter((d,i)=>d.text!==b[i].text).map(d=>d.name).join(",")==="incoming_ten_four_seven_eight_eleven_growing_profile");
 for(let i=0;i<a.length;i++){
  const x=a[i],y=b[i],r=inv.records[i];
  ck("header:"+x.name,x.name===y.name&&x.private===y.private&&x.text.slice(0,x.text.indexOf(":="))===y.text.slice(0,y.text.indexOf(":="))&&r.header_literal===true);
  ck("body-binding:"+x.name,eq(H(x.text),r.old_pin)&&eq(H(y.text),r.new_pin)&&r.whole_literal===(x.text===y.text));
 }
 ck("both-public-proofs-literal",a.filter(d=>!d.private).every(d=>d.text===b.find(v=>v.name===d.name).text)&&inv.all_public_proofs_literal===true);
 const ex=extract(src,aud,api.module);
 ck("two-imported-types",api.explicit_imported_types===2&&ex.endpoints.length===2);
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){
  ck("complete-literal-map:"+k,eq(ex[k],api[k])&&eq(api[k],oldApi[k])&&eq(binding[k],api[k]));
 }
 for(const n of ex.endpoints){
  ck("full-audit-type:"+n,ex.raw_public_types[n]===ex.raw_expanded_types[n]);
  ck("eleven-callers:"+n,ex.explicit_argument_counts[n]===11&&eq(ex.calls[n].args,ex.argument_order[n]));
  ck("axiom-print:"+n,src.includes("#print axioms "+n)&&aud.includes("#print axioms "+n));
 }
 ck("imports-options-literal",eq(old.split("\n").filter(l=>/^(import |set_option )/.test(l)),src.split("\n").filter(l=>/^(import |set_option )/.test(l))));
 ck("status-native-pending",status.native_acceptance===false&&binding.native_acceptance===false);
 ck("supplier-frame-disclosed",status.supplier_qualification.supplier_changed===false&&body("donor-source").split(status.supplier_qualification.matching_private_frame).length===2);
 ck("no-old-suite",status.old_scalar_and_author_suites_replayed===false);
 ck("bound-six-core-reads",binding.core_whole_readbacks.length===6&&binding.core_whole_readbacks.every(x=>x.whole_read===true&&x.ref===by.source.ref));
 ck("bound-source-audit",eq(binding.source,api.source)&&eq(binding.audit,api.audit));
 ck("no-admission",!/(?:^|\s)(?:sorry|admit|axiom|constant)\b/m.test(src));
 ck("original-fcc-unchanged",H(old).git_blob==="67aaba94ea041b2a2cd2e6b01a08985b6334f6f3");
 return {schema:"p196-focused-author-proof-repair-checks-v1",status:checks.every(c=>c.ok)?"AUTHOR_DELTA_CHECKS_PASS_NATIVE_PENDING":"FAIL",passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,checks,native_acceptance:false,lean_executed:false,old_suites_replayed:false};
}
module.exports={run};
