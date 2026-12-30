function checkLowerEightPerformance(I){
 const out=[],check=(name,pass,detail=null)=>out.push({name,pass:!!pass,detail});
 const H=(0,eval)(I.hash+"\n({fingerprint})");
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 const list=s=>[...s.matchAll(/^(?:private )?(?:theorem|def)\s+([A-Za-z0-9_]+)/gm)].map(x=>({name:x[1],offset:x.index}));
 const decls=s=>{const a=list(s);return Object.fromEntries(a.map((x,i)=>{const b=s.slice(x.offset,i+1<a.length?a[i+1].offset:s.length);const cut=b.search(/\n#(?:check|print axioms|eval)\b|\nend /);return [x.name,(cut<0?b:b.slice(0,cut)).trim()];}));};
 let f=I.old;
 for(const e of I.delta.edits){check("unique forward span "+e.name,f.split(e.before).length===2);f=f.replace(e.before,e.after);}
 check("whole forward",f===I.source);
 let b=I.source;
 for(const e of [...I.delta.edits].reverse()){check("unique inverse span "+e.name,b.split(e.after).length===2);b=b.replace(e.after,e.before);}
 check("whole inverse",b===I.old);
 check("exact current source hash",same(H.fingerprint(I.source),I.sourcePin));
 check("exact original source hash",same(H.fingerprint(I.old),I.oldPin));
 check("unchanged full audit hash",same(H.fingerprint(I.audit),I.auditPin));
 const markers=I.delta.markers;
 check("exact five fixed eval markers",(I.source.match(/^#eval /gm)||[]).length===5&&markers.every(x=>I.source.split(x.text).length===2));
 let plain=I.source;for(const m of markers)plain=plain.replace(m.text,"");
 const helperStart=plain.indexOf("private theorem immediate_base_tag"),helperEnd=plain.indexOf("private theorem immediate_endpoint_scalar");
 const helperText=plain.slice(helperStart,helperEnd);
 check("exact four helper declarations",same(list(helperText).map(x=>x.name),I.delta.new_private_helpers));
 const protectedSource=plain.slice(0,helperStart)+plain.slice(helperEnd);
 const old=decls(I.old),cur=decls(protectedSource),added=decls(helperText);
 check("all original declaration names retained",same(Object.keys(old),Object.keys(cur))&&Object.keys(old).length===40);
 for(const [name,body]of Object.entries(old)){
  const header=x=>{const proof=x.indexOf(":= by");const at=/^(?:private )?def /.test(x)||proof<0?x.indexOf(":="):proof;if(at<0)throw Error("missing complete header");return x.slice(0,at).trim();};
  check("unchanged complete header "+name,header(body)===header(cur[name]));
  if(!I.delta.changed_original_private_proofs.includes(name))check("unchanged other complete declaration "+name,body===cur[name]);
 }
 const changed=I.delta.changed_original_private_proofs;
 check("exactly two old private proofs change",Object.keys(old).filter(n=>old[n]!==cur[n]).length===2&&changed.every(n=>old[n]!==cur[n]&&old[n].startsWith("private theorem")));
 const query=s=>[...s.matchAll(/^#(?:check|print axioms) .+$/gm)].map(x=>x[0]);
 check("source query inventory unchanged",same(query(I.old),query(I.source))&&query(I.source).length===4);
 check("audit four queries retained",query(I.audit).length===4);
 check("all source options unchanged",same([...I.old.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...I.source.matchAll(/^set_option .+$/gm)].map(x=>x[0])));
 check("all imports unchanged",same([...I.old.matchAll(/^import .+$/gm)].map(x=>x[0]),[...I.source.matchAll(/^import .+$/gm)].map(x=>x[0])));
 check("no linter disabling or proof shortcuts",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b|set_option\s+linter\./.test(strip(I.source)));
 check("original 128-cell certificate byte exact",old.immediate_endpoint_closed===cur.immediate_endpoint_closed);
 const scalar=cur.immediate_endpoint_scalar,endpoint=cur.same_lower_eight_immediate_endpoint;
 check("scalar wrapper has no omega",!/\bomega\b/.test(scalar));
 check("all scalar bounds constructed before substitutions",scalar.indexOf("immediate_base_tag")<scalar.indexOf("subst t")&&scalar.indexOf("Nat.lt_succ_of_le gammaBit")<scalar.indexOf("subst t"));
 check("same-index wrapper has no omega",!/\bomega\b/.test(endpoint));
 check("same-index bounds use only same room and width",endpoint.includes("immediate_index_bounds W L j hLW room")&&endpoint.includes("incoming k after (Nat.le_refl _)")&&endpoint.includes("⟨base,roomTwo,matched,uValue"));
 check("actual R carry helper uses17 and measured row",endpoint.includes("immediate_large_column_carry 17 (carry R j) (carry R k)")&&endpoint.includes("(by decide) (by decide) bitR row"));
 check("actual Q carry helper uses15 and measured row",endpoint.includes("immediate_large_column_carry 15 (carry Q j) (carry Q k)")&&endpoint.includes("(by decide) (by decide) bitQ row"));
 check("actual C carry helper receives only local numeric constraints",endpoint.includes("immediate_carry_after_b_five\n      (carry B (N-(j+1))) (carry C j) (C j) (carry C k)\n      bitB bitC emit step"));
 check("reflected carry reuses exact retained helper",endpoint.includes("lower_eight_q_reflected (Q j) (carry R (L-k)) qCarry qFifteen"));
 for(const [name,body]of Object.entries(added)){
  check("Nat-only helper "+name,!/\b(?:carry|nextColumns|Admissible|Matched|LowerMismatch|UpperMismatch)\b/.test(body)&&/\(.*Nat/.test(body));
 }
 const cut=I.old.indexOf("/- New immediate Q=15 endpoint law.");
 check("entire retained288 prefix unchanged after marker removal",protectedSource.slice(0,cut)===I.old.slice(0,cut));
 check("marker ordering",markers.every((x,i)=>i===0||I.source.indexOf(markers[i-1].text)<I.source.indexOf(x.text)));
 check("no dynamic IO beyond fixed strings",I.source.split("\n").filter(x=>x.startsWith("#eval ")).every(x=>/^#eval IO\.println "P196_LOWER8_PERF01 0[1-5] [A-Z_]+"$/.test(x)));
 check("public theorem proof bytes unchanged",["same_selected_five_four_nine_lower_eight_high_return","same_selected_five_four_nine_immediate_endpoint"].every(n=>old[n]===cur[n]));
 return {schema:"p196-lower8-perf01-current-author-comparisons-v1",status:out.every(x=>x.pass)?"PASS":"FAIL",count:out.length,observations:out,original_native_rerun:0,old_suite:0,provider:0,closed_table_execution:0,native:0,measured_timeout_localization:false};
}
