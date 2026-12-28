function verifyHeaderMetadata(input,H,G){
 const checks=[],ck=(check,ok,detail)=>{checks.push({check,result:ok?"PASS":"FAIL",detail});if(!ok)throw Error(check);};
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const patch=(v,gs,reverse)=>{v=JSON.parse(JSON.stringify(v));for(const g of(reverse?[...gs].reverse():gs)){let p=v;for(const k of g.path.slice(0,-1))p=p[k];const k=g.path.at(-1);if(!eq(p[k],reverse?g.after:g.before))throw Error("patch precondition");p[k]=reverse?g.before:g.after;}return v;};
 const old=JSON.parse(input.old_api),cur=JSON.parse(input.current_api),inv=JSON.parse(input.api_inverse),peer=JSON.parse(input.peer_batch),vi=JSON.parse(input.verifier_inverse);
 ck("API inverse exact forward",JSON.stringify(patch(old,inv.groups,false),null,2)+"\n"===input.current_api,{groups:inv.groups.length});
 ck("API inverse exact reverse",JSON.stringify(patch(cur,inv.groups,true),null,2)+"\n"===input.old_api,inv.before);
 ck("only exact header metadata fields",inv.groups.length===132&&inv.groups.filter(g=>g.path.at(-1)==="header_end_utf16").length===130&&inv.groups.filter(g=>g.path.at(-1)==="header").length===2&&inv.groups.every(g=>["header","header_end_utf16"].includes(g.path.at(-1))),{end_fields:130,header_texts:2});
 let count=0;
 for(let gi=0;gi<cur.function_API.groups.length;gi++){
  const gr=cur.function_API.groups[gi],og=old.function_API.groups[gi],body=input.sources[gr.file];
  ck("whole current executable "+gr.file,eq(G.textPin(body),gr.current_source)&&eq(gr.baseline_source,gr.current_source),gr.current_source);
  for(let di=0;di<gr.definitions.length;di++)for(const side of ["baseline","current"]){
   const s=gr.definitions[di][side],o=og.definitions[di][side],name=gr.definitions[di].name,p=peer.exact_corrections[count++];
   ck("peer correction "+gr.file+"."+name+" "+side,p.path==="function_API.groups["+gi+"].definitions["+di+"]."+side&&p.old_header===o.header&&p.new_header===s.header&&p.old_header_end_utf16===o.header_end_utf16&&p.new_header_end_utf16===s.header_end_utf16,{path:p.path});
   ck("exact source signature "+gr.file+"."+name+" "+side,s.header_end_utf16===s.start_utf16+s.header.length&&body.slice(s.start_utf16,s.header_end_utf16)===s.header&&s.header.startsWith("def "+name+"(")&&s.header.endsWith(":")&&!s.header.includes("\n")&&(name!=="alarm"||gr.file!=="wrapper"||s.header==="def alarm(signum, frame):"),{start:s.start_utf16,end:s.header_end_utf16,header:s.header});
   ck("complete definition unchanged "+gr.file+"."+name+" "+side,s.start_utf16===o.start_utf16&&s.end_utf16===o.end_utf16&&s.text===o.text&&eq(s.pin,o.pin)&&eq(G.textPin(s.text),s.pin)&&body.slice(s.start_utf16,s.end_utf16)===s.text,s.pin);
  }
 }
 ck("complete 65 definitions and130 headers",count===130&&cur.function_API.count===65,{definitions:65,headers:count});
 let v=input.old_verifier;
 for(const g of vi.verifier.groups){ck("verifier unique forward region",v.split(g.before).length-1===g.occurrences,{occurrences:g.occurrences});v=v.split(g.before).join(g.after);}
 ck("whole verifier forward",v===input.current_verifier,vi.verifier.after);
 for(const g of [...vi.verifier.groups].reverse())v=v.split(g.after).join(g.before);
 ck("whole verifier reverse",v===input.old_verifier,vi.verifier.before);
 ck("whole inputs forward",JSON.stringify(patch(JSON.parse(input.old_inputs),vi.inputs.groups,false),null,2)+"\n"===input.current_inputs,vi.inputs.after);
 ck("whole inputs reverse",JSON.stringify(patch(JSON.parse(input.current_inputs),vi.inputs.groups,true),null,2)+"\n"===input.old_inputs,vi.inputs.before);
 return{schema:"p196.e8.fifth-carry624-native02.header-metadata-checks.v1",status:"PASS",check_count:checks.length,checks,runtime_executable_changes:0,source_changes:0,runtime_invocations:0};
}