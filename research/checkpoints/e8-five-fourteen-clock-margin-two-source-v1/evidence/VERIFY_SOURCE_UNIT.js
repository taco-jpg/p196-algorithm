(function(input,G,P){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),c=(name,ok,detail)=>{checks.push({name,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(name);},files=input.files;
 for(const[r,f]of Object.entries(files))c("complete file "+r,eq(G.textPin(f.text),f.pin),f.pin);
 function span(x,f,n){c(n+" exact type",f.text.slice(x.start_utf16,x.type_end_utf16)===x.header&&eq(G.textPin(x.header),x.header_pin),x.header_pin);c(n+" exact body",f.text.slice(x.start_utf16,x.end_utf16)===x.definition&&eq(G.textPin(x.definition),x.definition_pin),x.definition_pin);}
 for(const[role,api,decls,pubs]of[["source",input.api,9,1],["composition_source",input.composition_api,2,2]]){
  const f=files[role],own=P.declarations(f.text);c(role+" declarations",eq(own,api.declarations)&&own.length===decls,own.map(x=>x.name));
  c(role+" imports",eq([...f.text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),api.imports),api.imports);
  c(role+" options",eq([...f.text.matchAll(/^set_option .+$/gm)].map(x=>x[0]),api.options)&&api.options.length===4,api.options);
  const publicTypes=own.filter(x=>!x.private&&x.kind==="theorem").map(x=>({name:api.namespace+"."+x.name,header:x.header,header_pin:x.header_pin}));
  c(role+" public types",eq(publicTypes,api.public_types)&&publicTypes.length===pubs,publicTypes.map(x=>x.name));
  c(role+" print order",eq([...f.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>api.namespace+"."+x[1]),api.printed_endpoints)&&eq(publicTypes.map(x=>x.name),api.printed_endpoints),api.printed_endpoints);
  c(role+" no proof bypass",!/(^|[^A-Za-z_])(sorry|admit|axiom|native_decide|unsafe)([^A-Za-z_]|$)/m.test(P.mask(f.text).replace(/^#print axioms .*$/gm,"")),"UNCOMPILED");
  for(const x of own)span(x,f,role+" "+x.name);
  for(const x of api.complete_supplier_declarations){c(role+" supplier source "+x.qualified_name,eq(files[x.role].pin,x.source),x.source);span(x,files[x.role],role+" supplier "+x.qualified_name);}
  for(const x of api.private_aliases){c(role+" private accessor "+x.name,f.text.slice(x.start_utf16,x.end_utf16)===x.definition&&eq(G.textPin(x.definition),x.definition_pin)&&x.supplier.private&&x.definition.includes("`"+x.supplier.qualified_name),x.definition_pin);span(x.supplier,files[x.supplier.role],role+" alias target "+x.name);}
 }
 const old=JSON.parse(files.previous_dependencies.text),oldC=JSON.parse(files.previous_composition_dependencies.text),d=input.dependencies,cd=input.composition_dependencies;
 c("foundation100 original + acceptedCrop",Object.keys(d.original622_records).length===100&&d.accepted_dependency_count===101&&eq(d.accepted_crop,old.accepted_crop),101);
 for(const[m,r]of Object.entries(d.original622_records))c("foundation full original "+m,eq(r,old.original622_records[m]),r.source_sha256);
 c("foundation106 logical / four pending",d.logical_count===106&&d.logical_order.length===106&&d.pending_provider_count===4,d.pending_suppliers.map(x=>x.module));
 c("composition140 logical / thirty pending",cd.logical_module_count===140&&cd.logical_order.length===140&&cd.pending_provider_count===30,140);
 for(const[m,r]of Object.entries(cd.original622_records))c("composition full original "+m,eq(r,oldC.original622_records[m]),r.source_sha256);
 for(const[which,dep]of[["foundation",d],["composition",cd]]){
  const pos=Object.fromEntries(dep.logical_order.map((m,i)=>[m,i]));c(which+" unique order",Object.keys(dep.logical_modules).length===dep.logical_order.length&&new Set(dep.logical_order).size===dep.logical_order.length,dep.logical_order.length);
  for(const[m,r]of Object.entries(dep.logical_modules))for(const imp of r.imports){if(dep.toolchain_imports.includes(imp))continue;c(which+" import "+m+" -> "+imp,pos[imp]!==undefined&&pos[imp]<pos[m],{from:pos[m],to:pos[imp]});}
  for(const r of dep.pending_suppliers){const f=Object.values(files).find(f=>eq(f.pin,r.source));c(which+" pending full source "+r.module,!!f,r.source);c(which+" pending imports "+r.module,eq([...f.text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),r.imports),r.imports);}
  c(which+" no input union",dep.runtime_input_map===null&&dep.accepted_object_union_created===false,"No admitted union");
 }
 c("foundation target classification",d.logical_modules[input.api.module].kind==="NEW_SOURCE_ONLY_TARGET",d.logical_modules[input.api.module].kind);
 c("composition same-unit provider classification",cd.logical_modules[input.api.module].kind==="PENDING_SOURCE_ONLY_PROVIDER",cd.logical_modules[input.api.module].kind);
 const s=files.source.text;c("same k R h at both actual trace calls",s.includes("existingFiveFourteenActualTrace k R hk h hw")&&s.includes("existingFiveFourteenLateTrace k R hk h (by omega)"),"No alternate return");
 c("actual successor high15 scan10",s.includes("late.high 15 9")&&s.includes("late.high_bits 15 10")&&s.includes("highAt (fullRow k R 15) (rightFrameAt 15).highIn 10=1"),"Current9 and successor10");
 c("exact crop15 public attachment",s.includes("existingFiveFourteenCrop15 _ _ _ late pair.1")&&s.includes("rw [pair.2,next] at cropped"),"Raw9 -> target8");
 c("exact old even16 and odd17 reuse",s.includes("existingFiveFourteenNineSmall _ _ _ late 16")&&s.includes("existingFiveFourteenOddLower _ _ _ late 17"),"Existing SAME actual port supplier");
 c("composition width8 is explicit",files.composition_source.text.includes("have hw : 8≤(R 0).length := by omega"),"n>=3 and anchor");
 c("no new scalar inlet hypothesis",input.api.public_types[0].header.includes("(h : EightBulkMass.ReturningRightCaps (304*k) R)")&&!input.api.public_types[0].header.includes("highAt"),"Physical port derived internally");
 for(const row of input.rows){
  let count=0;const arrays=[];function go(i,a){if(i===row.input.length){arrays.push(a);return;}for(let v=row.input[i][0];v<=row.input[i][1];v++)go(i+1,a.concat(v));}go(0,[]);
  for(const A of arrays)for(let bit=0;bit<2;bit++){const L=[row.u%2],H=Array(A.length+1);H[A.length]=bit;for(let i=0;i<A.length;i++)L[i+1]=Math.floor((A[i]+L[i])/10);for(let i=A.length-1;i>=0;i--)H[i]=Math.floor((A[i]+H[i+1])/10);const B=row.output.map((_,i)=>(A[i]+L[i])%10+(row.u%2?(A[i]+H[i+1])%10:((i?A[i-1]:0)+H[i])%10));c("new row scalar "+row.u+"/"+count,B.every((v,i)=>row.output[i][0]<=v&&v<=row.output[i][1]),{A,tail:bit,B});count++;}
  c("row nonempty "+row.u,count===row.checked_assignments,count);
 }
 c("seven new row steps",input.rows.length===7&&input.rows[6].output[0][0]===7&&input.rows[6].output[1][0]===9,"phase15 pair7/9");
 return{schema:"e8-five-fourteen-clock-author-static-v1",status:"PASS_SOURCE_API_DEPENDENCIES_AND_BOUNDED_ROWS_ONLY_UNCOMPILED",pass_count:checks.length,fail_count:0,checks,compiler:false,original_acquisition:false,binary_read:false,ref_write:false};
})
