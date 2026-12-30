function reviewLightSources(input,H){
 const checks=[], comparisons=[];
 const ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name+(detail?": "+JSON.stringify(detail):""));};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const normPin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const source=p=>{const x=input.texts[p.git_blob];ck("source.present."+p.git_blob,!!x);ck("source.full_pin."+p.git_blob,same(H.pin(x.text),normPin(p)));return x.text;};
 function nsAt(t,pos){let ns="";for(const m of t.slice(0,pos).matchAll(/^(namespace|end)(?:\s+([A-Za-z0-9_.]+))?\s*$/gm)){if(m[1]==="namespace")ns=m[2];else ns="";}return ns;}
 function declNames(t){return [...t.matchAll(/^(?:private )?(?:theorem|lemma|def|abbrev|structure|inductive) ([A-Za-z0-9_]+)\b/gm)].map(m=>nsAt(t,m.index)+"."+m[1]);}
 function prints(t){return [...t.matchAll(/^#print axioms (\S+)$/gm)].map(m=>({raw:m[0],name:m[1].startsWith("W20ScalarT240.")?m[1]:nsAt(t,m.index)+"."+m[1]}));}
 function imports(t){return [...t.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);}
 function record(r,tag){
  const t=source(r.source),at=t.indexOf(r.full);ck(tag+".full_interval",at>=0&&H.utf8(t.slice(0,at)).length===r.start_byte&&H.utf8(t.slice(0,at+r.full.length)).length===r.end_byte);
  ck(tag+".reconstruction",r.type+r.separator+r.body===r.full);
  for(const field of ["full","type","body"])ck(tag+"."+field+"_pin",same(H.pin(r[field]),r[field+"_pin"]));
  ck(tag+".kernel_name",r.qualified_name===nsAt(t,at)+"."+r.name);
  ck(tag+".declaration_prefix",new RegExp("^(?:private )?"+r.kind+" "+r.name+"\\b").test(r.full));
  return r;
 }
 const a=input.splitApi;
 for(const [label,records]of [["old",a.original_declarations],["current",a.current_declarations],["called",a.called_declarations]])for(const r of records)record(r,label+"."+r.qualified_name);
 ck("split.full_count",a.original_declarations.length===34&&a.current_declarations.length===34&&a.called_declarations.length===1);
 const old=new Map(a.original_declarations.map(r=>[r.qualified_name,r])),cur=new Map(a.current_declarations.map(r=>[r.qualified_name,r]));
 ck("split.no_duplicate_names",old.size===34&&cur.size===34);
 for(const [n,o]of old){const c=cur.get(n);ck("split.same_declaration."+n,!!c&&o.full===c.full&&o.type===c.type&&o.separator===c.separator&&o.body===c.body&&o.kind===c.kind);comparisons.push({kind:"moved_or_retained_declaration",qualified_name:n,original:o,current:c});}
 ck("split.moved_count",a.moved.length===14);
 ck("split.moves_exact",same(a.moved.map(r=>r.qualified_name).sort(),[...old.keys()].filter(n=>old.get(n).module!==cur.get(n).module).sort()));
 let opCount=0;
 function inverse(r,label,offsetKey){
  let t=source(r.original);const before=t;for(const [i,op]of r.operations.entries()){const offset=op[offsetKey];ck(label+".forward_slice."+i,t.slice(offset,offset+op.before.length)===op.before);t=t.slice(0,offset)+op.after+t.slice(offset+op.before.length);opCount++;}
  ck(label+".whole_forward",t===source(r.current));const after=t;for(const [i,op]of [...r.operations].reverse().entries()){const offset=op[offsetKey];ck(label+".reverse_slice."+i,t.slice(offset,offset+op.after.length)===op.after);t=t.slice(0,offset)+op.before+t.slice(offset+op.after.length);}
  ck(label+".whole_inverse",t===before);comparisons.push({kind:"whole_source_inverse",module:r.module,original:r.original,current:r.current,original_text:before,current_text:after,operations:r.operations});return {before,after};
 }
 for(const r of input.splitInverse.compatibility){const z=inverse(r,"split.inverse."+r.module,"offset_char");ck("split.prints."+r.module,same(prints(z.before),prints(z.after)));}
 ck("split.inverse_operations",opCount===20);
 for(const r of input.splitIndex.sources){const p=normPin(r),t=source(p);ck("split.index.imports."+r.module,same(imports(t),r.imports));ck("split.index.declarations."+r.module,same(declNames(t),r.declarations.map(d=>d.name)));ck("split.index.prints."+r.module,same(prints(t).map(x=>x.raw),r.print_commands));}
 ck("split.compatibility_print_total",a.print_ownership.reduce((n,r)=>n+r.commands.length,0)===20);
 for(const r of a.print_ownership){const t=source(r.source);ck("split.print_custody."+r.module,same(prints(t).map(x=>x.raw),r.commands));}
 const runtimeOriginal=[],runtimeCurrent=[];
 for(const r of input.runtimeInverse.records){const z=inverse(r,"runtime.inverse."+r.module,"offset");runtimeOriginal.push({module:r.module,pin:r.original,text:z.before});runtimeCurrent.push({module:r.module,pin:r.current,text:z.after});}
 for(const [k,r]of [["through27",input.through27Inverse],["nocode",input.nocodeInverse]]){const z=inverse(r,"runtime."+k,"offset");const b=z.before.slice(z.before.indexOf("namespace ")),c=z.after.slice(z.after.indexOf("namespace "));ck("runtime."+k+".whole_namespace",b===c);ck("runtime."+k+".print_custody",same(prints(z.before),prints(z.after)));}
 const movedDest={alias:input.runtimeSources.sources.find(r=>r.module.endsWith("ShorterGuardSupport")),thirdDepth:input.runtimeSources.sources.find(r=>r.module.endsWith("ShorterGuardSupport")),caps_shorter_guards:input.runtimeSources.sources.find(r=>r.module.endsWith("ShorterGuardSupport")),caps_forced_one_forward_mem:input.runtimeSources.sources.find(r=>r.module.endsWith("ForcedOneTransport"))};
 for(const [name,r]of Object.entries(input.runtimeInverse.moved_blocks)){const t=source(r.original),dest=source(movedDest[name].pin);ck("runtime.moved.original."+name,t.includes(r.bytes));ck("runtime.moved.current."+name,dest.includes(r.bytes));comparisons.push({kind:"complete_runtime_moved_block",name,original:r.original,current:movedDest[name].pin,full_with_documentation:r.bytes});}
 const runtimeNewModules=input.runtimeSources.sources.filter(r=>r.previous_source===null);
 const runtimeOldPrints=runtimeOriginal.flatMap(r=>prints(r.text).map(p=>p.name)).sort(),runtimeNewPrints=[...runtimeCurrent,...runtimeNewModules.map(r=>({text:source(r.pin)}))].flatMap(r=>prints(r.text).map(p=>p.name)).sort();
 ck("runtime.print_custody",same(runtimeOldPrints,runtimeNewPrints));
 const beforeNames=runtimeOriginal.flatMap(r=>declNames(r.text)).sort(),afterNames=[...runtimeCurrent,...runtimeNewModules.map(r=>({text:source(r.pin)}))].flatMap(r=>declNames(r.text)).sort();
 ck("runtime.kernel_name_custody",same(beforeNames,afterNames)&&new Set(afterNames).size===afterNames.length);
 for(const r of input.runtimeSources.sources){const t=source(r.pin);ck("runtime.index.imports."+r.module,same(imports(t),r.imports));ck("runtime.index.prints."+r.module,same(prints(t).map(x=>x.name),r.printed_declarations));}
 ck("all.source_invocation_absent",input.runtimeInverse.subject_invocations===0);
 return{schema:"p196-independent-light-source-comparison-v1",status:"PASS_SOURCE_ONLY_NOT_INVOKED",counts:{checks:checks.length,split_declarations:34,moved_split_declarations:14,runtime_moved_declarations:4,whole_inverse_operations:opCount,split_historical_prints:20,runtime_historical_prints:runtimeOldPrints.length},checks,comparisons};
}