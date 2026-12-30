function checkCoreEntryOverlay(B,H){
 const checks=[],check=(id,ok,detail)=>{checks.push({id,pass:!!ok,detail});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), imports=t=>[...t.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
 const files=B.files,ix=B.index,A=B.api;
 for(const s of A.source_map){const f=files[s.source.git_blob];check("source:"+s.module+":"+s.source.git_blob,!!f&&eq(H.pin(f.text),s.source),s.source);}
 for(const r of [...A.own,...A.original_own,...A.called]){
  const f=files[r.source.git_blob],id=r.source.git_blob+":"+r.qualified_name;
  check("full-pin:"+id,eq(H.pin(r.full),r.full_pin),r.full_pin);
  check("type-pin:"+id,eq(H.pin(r.type),r.type_pin),r.type_pin);
  check("body-pin:"+id,eq(H.pin(r.body),r.body_pin),r.body_pin);
  check("assembly:"+id,r.type+r.separator+r.body===r.full,{separator:r.separator});
  check("interval:"+id,!!f&&eq(Array.from(H.utf8(f.text).slice(r.start_byte,r.end_byte)),Array.from(H.utf8(r.full))),{start:r.start_byte,end:r.end_byte});
  check("kernel-name:"+id,r.qualified_name===r.namespace+"."+r.name,{namespace:r.namespace,name:r.name});
 }
 const old=new Map(A.original_own.map(r=>[r.qualified_name,r])),now=new Map(A.own.map(r=>[r.qualified_name,r]));
 check("own-counts",old.size===31&&now.size===31,{old:old.size,current:now.size});
 for(const [n,r]of now){const o=old.get(n);for(const k of ["kind","name","namespace","qualified_name","full","type","separator","body"])check("declaration-unchanged:"+n+":"+k,!!o&&o[k]===r[k],{field:k});}
 for(const s of ix.sources){const t=files[s.source.git_blob].text;check("imports:"+s.module,eq(imports(t),s.imports),s.imports);const ns=t.match(/^namespace\s+(\S+)/m)?.[1],prints=[...t.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1].startsWith("W20ScalarT240.")?x[1]:ns+"."+x[1]);check("prints:"+s.module,eq(prints,s.printed_declarations),prints);check("source-index-identity:"+s.module,eq(H.pin(t),s.source),s.source);check("no-forbidden:"+s.module,!/\bsorry\b|\badmit\b|\baxiom\s+|native_decide|unsafe\s/.test(t),null);}
 let operations=0;
 for(const op of B.inverse.operations){
 const current=files[op.current.git_blob].text;
 if(op.original===null){check("creation:"+op.module,current===op.creation,op.current);const o=files[op.origin.source.git_blob].text;check("moved-block:"+op.module,o.slice(op.origin.start_char,op.origin.end_char)===op.origin.complete_moved_block,op.origin.block_pin);check("moved-block-pin:"+op.module,eq(H.pin(op.origin.complete_moved_block),op.origin.block_pin),op.origin.block_pin);check("creation-contains-block:"+op.module,current.includes(op.origin.complete_moved_block),null);operations++;continue;}
 const original=files[op.original.git_blob].text;let forward=original;
 for(const [j,r]of [...op.regions].sort((a,b)=>b.position-a.position).entries()){check("forward-region:"+op.module+":"+j,forward.slice(r.position,r.position+r.old.length)===r.old,{position:r.position});check("original-byte-offset:"+op.module+":"+j,H.utf8(original.slice(0,r.position)).length===r.original_byte_position,{expected:r.original_byte_position});forward=forward.slice(0,r.position)+r.new+forward.slice(r.position+r.old.length);operations++;}
 check("whole-forward:"+op.module,forward===current,{old:op.original,current:op.current});
 let back=current;for(const [j,r]of [...op.regions].sort((a,b)=>b.current_position-a.current_position).entries()){check("reverse-region:"+op.module+":"+j,back.slice(r.current_position,r.current_position+r.new.length)===r.new,{position:r.current_position});back=back.slice(0,r.current_position)+r.old+back.slice(r.current_position+r.new.length);}
 check("whole-reverse:"+op.module,back===original,op.original);
 }
 for(const s of ix.sources.filter(s=>s.kind==="HISTORICAL_COMPATIBILITY_WRAPPER"||s.kind==="IMPORT_ONLY_SUCCESSOR")){const before=[...files[s.original_source.git_blob].text.matchAll(/^#print axioms\s+(.+)$/gm)].map(x=>x[1]),after=[...files[s.source.git_blob].text.matchAll(/^#print axioms\s+(.+)$/gm)].map(x=>x[1]);check("historical-print-custody:"+s.module,eq(before,after),{count:before.length});}
 const moved=A.own.filter(r=>r.module!==old.get(r.qualified_name)?.module);
 check("exact-eleven-moves",moved.length===11&&eq(moved.map(r=>r.qualified_name).sort(),ix.moves.flatMap(m=>m.names.map(n=>m.namespace+"."+n)).sort()),{count:moved.length});
 check("all-26-prints-retained",ix.sources.reduce((n,s)=>n+s.printed_declarations.length,0)===26,null);
 check("new-cores-no-prints",ix.sources.filter(s=>s.kind==="EXACT_DECLARATION_RELOCATION_CORE").every(s=>s.printed_declarations.length===0),null);
 return {schema:"p196-core-entry-overlay-independent-comparison-v1",counts:{checks:checks.length,failed:checks.filter(x=>!x.pass).length,sources:8,whole_source_texts:A.source_map.length,own:31,original_own:31,called:11,relocations:11,historical_prints:26,inverse_atomic_edits:operations},checks,invocations:{native:0,predicates:0,finite_proof:0}};
}