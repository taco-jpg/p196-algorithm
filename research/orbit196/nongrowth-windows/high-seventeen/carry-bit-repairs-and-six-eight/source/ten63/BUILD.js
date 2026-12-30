function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 let source=I.source.raw;
 for(const d of I.delta){if(source.split(d.old).length!==2)throw Error("Patch not unique "+d.name);source=source.replace(d.old,d.new);}
 let inverse=source;for(const d of [...I.delta].reverse()){if(inverse.split(d.new).length!==2)throw Error("Inverse not unique "+d.name);inverse=inverse.replace(d.new,d.old);}
 if(inverse!==I.source.raw)throw Error("Whole source inverse");
 const audit=I.audit.raw;
 const endpoints=I.public_endpoints.map(e=>{const old=P.decl(I.source.raw,"theorem "+e.name),now=P.decl(source,"theorem "+e.name);
 if(old.header!==now.header||now.names.length!==e.arity)throw Error("Public header "+e.name);
 return{name:e.name,arity:e.arity,arguments:now.names,complete_type:"∀ "+now.domain+", "+now.result};});
 const privates=[...I.source.raw.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 const privateBlock=(s,n)=>{const start=s.indexOf("private theorem "+n),tail=s.slice(start+1),end=tail.search(/\n(?:private theorem |theorem |#print axioms |end )/);return s.slice(start,end<0?undefined:start+1+end);};
 for(const n of privates)if(n!=="narrow_three_ten_profiles"&&privateBlock(source,n)!==privateBlock(I.source.raw,n))throw Error("Changed other private "+n);
 if(P.decl(source,"private theorem narrow_three_ten_profiles").header!==P.decl(I.source.raw,"private theorem narrow_three_ten_profiles").header)throw Error("Private scalar header changed");
 const metadata=JSON.stringify({schema:"p196-ten-future63-proof-repair-endpoints-v1",status:I.status,module:I.module,source:pin(source),audit:pin(audit),endpoints,unchanged_private_declarations:privates.filter(n=>n!=="narrow_three_ten_profiles"),prior_source:I.source.pin,native_failure:I.native_failure.pin,budget:I.budget,native:0},null,2)+"\n";
 const delta=JSON.stringify({schema:"p196-ten-future63-exact-proof-only-delta-v1",before:I.source.pin,after:pin(source),audit_unchanged:I.audit.pin,spans:I.delta,whole_forward_and_inverse:true,all_public_headers_literal:true,all_other_private_declarations_literal:true,strict_linter_suppression:false,native_failure:I.native_failure.pin,budget:I.budget},null,2)+"\n";
 const history=JSON.stringify({schema:"p196-ten-future63-repair-history-v1",failed_source:I.source.pin,failed_native_result:I.native_failure.pin,old_complete_reproduction:I.old_complete_reproduction.pin,old_independent_reproduction:I.old_independent_reproduction.pin,observed_errors:["private narrow_three_ten_profiles omega at107/108","strict unnecessarySimpa at258/259"],source_semantics_not_changed:true,native_after_repair:"not_run",budget:I.budget},null,2)+"\n";
 return Object.fromEntries(Object.entries({source,audit,metadata,delta,history}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}