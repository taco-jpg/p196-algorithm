function authenticateFutureTwoInputs(input,H) {
  const checks=[],modules=[];
  const check=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=s=>{const p=H.pin(s);return {bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1};};
  for(const [name,r] of Object.entries(input.records)){const p=pin(r.content);check("complete text bytes and hashes "+name,eq(p,r.pin)&&p.git_blob===r.reported_git);}
  for(const [index,key] of input.source_order.entries()){
    const source=input.records[key+"_source"],audit=input.records[key+"_audit"],peerRecord=input.records[key+"_peer"],peer=JSON.parse(peerRecord.content);
    check("genuine source schema "+key,peer.schema==="p196-independent-source-api-review-v1");
    check("genuine source pending status "+key,peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.native_acceptance===false);
    check("genuine zero blockers "+key,peer.checks_failed===0&&peer.blockers.length===0);
    check("actual current paired review "+key,peer.reviewed_commit===source.commit&&peer.source.commit===source.commit&&peer.audit.commit===audit.commit&&source.commit===audit.commit);
    for(const role of ["source","audit"]){const record=input.records[key+"_"+role],declared=peer[role];check("genuine actual "+key+" "+role+" pin",declared.path===record.path&&declared.bytes===record.pin.bytes&&declared.sha256===record.pin.sha256&&declared.git_blob_sha1===record.pin.git_blob&&(!declared.git_blob||declared.git_blob===record.pin.git_blob));}
    const imports=[...source.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]),module=peer.module;
    check("Foundation only "+key,eq(imports,["P196.Foundations.LychrelDigitSums"]));
    for(const field of ["imports","direct_imports"]){if(peer[field]!==undefined)check("genuine imports field "+key+" "+field,eq(peer[field],imports));}
    check("sole audit module import "+key,eq([...audit.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]));
    const publics=[...source.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],examples=[...audit.content.matchAll(/^example\b/gm)],endpoints=publics.map(m=>module+"."+m[1]);
    check("complete selected endpoint count "+key,publics.length===input.required_full_endpoint_counts[index]&&examples.length===publics.length);
    check("genuine ordered FQN list "+key,eq(endpoints,peer.endpoints));
    const rawPublic={},rawAudit={},fullPublic={},fullAudit={};
    for(let i=0;i<publics.length;i++){const m=publics[i],f=endpoints[i],start=m.index+m[0].length,end=source.content.indexOf(":=",start),am=examples[i],as=am.index+am[0].length,ae=audit.content.indexOf(":=",as);
      rawPublic[f]=source.content.slice(start,end);rawAudit[f]=audit.content.slice(as,ae);fullPublic[f]=rawPublic[f].trim();fullAudit[f]=rawAudit[f].trim();
      check("literal complete public/audit type "+f,fullPublic[f]===fullAudit[f]);
      check("actual genuine complete public type "+f,peer.full_public_types[f]===fullPublic[f]);
      check("actual genuine expanded type "+f,peer.full_expanded_types[f]===fullAudit[f]);
      check("actual raw public span "+f,peer.raw_public_types[f]===rawPublic[f]);
      check("actual raw audit span "+f,peer.raw_expanded_types[f]===rawAudit[f]);
      check("nine explicit public callers "+f,peer.explicit_argument_counts[f]===9);
    }
    check("strict complete-type match flag "+key,peer.full_expanded_audit_matches_public_type_byte_for_byte===true);
    const sp=[...source.content.matchAll(/^#print axioms (.+)$/gm)],ap=[...audit.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
    const literalSourceCommands=sp.map(m=>m[1]),resolvedSourceCommands=literalSourceCommands.map(n=>n.includes(".")?n:module+"."+n);
    check("source namespace-resolved FQN prints "+key,eq(resolvedSourceCommands,endpoints)&&literalSourceCommands.every(n=>endpoints.includes(n)||/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)));
    check("sole source namespace and closing namespace "+key,eq([...source.content.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[module])&&eq([...source.content.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[module]));
    if(peer.source_axiom_commands!==undefined)check("genuine source print annotation resolves correctly "+key,eq(peer.source_axiom_commands.map(n=>n.includes(".")?n:module+"."+n),endpoints));
    check("audit exact FQN prints "+key,eq(ap,endpoints));
    check("source prints within namespace "+key,sp.every(m=>m.index>source.content.indexOf("namespace "+module+"\n")&&m.index<source.content.lastIndexOf("end "+module)));
    check("source no explicit proof escape "+key,!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(source.content)&&!/^\s*(?:axiom|unsafe|opaque)\b/m.test(source.content));
    const final=JSON.parse(input.records[key+"_peer_final"].content),readbacks=key==="u9"?final.complete_readbacks:final.readbacks;
    const actual=readbacks.filter(r=>(r.path||r.filename||"").endsWith("COMBINED_REVIEW.json"));
    check("sealed genuine report exact final readback "+key,actual.length===1&&actual[0].bytes===peerRecord.pin.bytes&&actual[0].sha256===peerRecord.pin.sha256&&actual[0].git_blob===peerRecord.pin.git_blob);
    const authorFinal=JSON.parse(input.records[key+"_author_final_receipt"].content),sourceReadbacks=key==="u9"?authorFinal.source_readbacks:authorFinal.source_and_audit_readbacks;
    for(const role of ["source","audit"]){const r=input.records[key+"_"+role],found=sourceReadbacks.find(x=>x.path===r.path);check("author final exact original paired "+key+" "+role,Boolean(found)&&found.commit===r.commit&&found.bytes===r.pin.bytes&&found.sha256===r.pin.sha256&&found.git_blob===r.pin.git_blob);}
    modules.push({module,endpoints,imports,source_axiom_commands:literalSourceCommands,source_axiom_resolved_endpoints:resolvedSourceCommands,source_axiom_namespace:module,audit_axiom_commands:ap,genuine_source_axiom_commands_annotation:peer.source_axiom_commands??null,source:{commit:source.commit,path:source.path,...source.pin},audit:{commit:audit.commit,path:audit.path,...audit.pin},genuine_review:{commit:peerRecord.commit,path:peerRecord.path,...peerRecord.pin},genuine_review_final:input.records[key+"_peer_final"].commit,author_final:input.records[key+"_author_final_receipt"].commit,raw_public_types:rawPublic,raw_expanded_types:rawAudit,full_public_types:fullPublic,full_expanded_types:fullAudit,explicit_argument_counts:peer.explicit_argument_counts,source_native_acceptance:false});
  }
  const alignment=JSON.parse(input.records.ten_alignment.content);
  check("Ten report native-format alignment is documentary",alignment.source_changed===false&&alignment.audit_changed===false&&alignment.native_acceptance===false&&alignment.checks.length===12&&alignment.checks.every(c=>c.pass));
  check("exact two modules and full four endpoints",modules.length===2&&modules.reduce((n,m)=>n+m.endpoints.length,0)===4);
  check("no cross-new dependency",modules.every(m=>m.imports.every(x=>!modules.some(q=>q.module===x))));
  check("no future native base or acceptance assumption",input.native_base===null&&input.accepted_count===null&&input.accepted_exclusions===null&&input.native_core===null);
  check("all prohibited operations zero",Object.values(input.operations).every(n=>n===0));
  return {schema:"p196-future-two-authenticated-input-staging-v1",status:checks.every(c=>c.pass)?"AUTHENTICATED_INPUTS_ONLY_OUTCOME_PENDING":"INPUT_AUTHENTICATION_FAILED",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,modules,new_module_count:2,new_endpoint_count:4,native_base:null,native_core:null,accepted_target_count:null,accepted_exclusions:null,production_controller_executed:false};
}
