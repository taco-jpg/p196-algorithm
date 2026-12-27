function checkIncoming(I,H){
 const checks=[],ck=(name,passed)=>{checks.push({name,passed:!!passed});if(!passed)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
 const source=I.source,audit=I.audit,before=I.baseline,b=I.bindings,ns=b.module;
 ck("actual baseline source identity",eq(H(before),I.delta.before));
 ck("actual completed source identity",eq(H(source),I.delta.after)&&eq(H(source),b.source_pin));
 ck("actual imported audit identity",eq(H(audit),b.audit_pin));
 ck("source origin bound",b.source_origin_commit===I.core_metadata.sha&&b.audit_origin_commit===I.core_metadata.sha&&b.reviewed_snapshot_commit===I.core_metadata.sha);
 ck("actual continuation parent",I.core_metadata.parents.length===1&&I.core_metadata.parents[0].sha===I.baseline_metadata.sha&&I.baseline_metadata.sha===I.delta.baseline_commit);
 ck("baseline approved sole parent",I.baseline_metadata.parents.length===1&&I.baseline_metadata.parents[0].sha==="9bf2b850452b0b83304662bae56f175f7e5aa51b");
 let forward=before;for(const f of I.delta.frames){ck("forward occurrence "+f.id,forward.split(f.before).length-1===f.count);forward=forward.split(f.before).join(f.after);}ck("complete source forward",forward===source);
 let inverse=source;for(const f of [...I.delta.frames].reverse()){ck("inverse occurrence "+f.id,inverse.split(f.after).length-1===f.count);inverse=inverse.split(f.after).join(f.before);}ck("complete source inverse",inverse===before);
 const declarations=s=>[...s.matchAll(/^private (?:def|theorem) ([A-Za-z0-9_]+)\b/gm)];
 const old=declarations(before),now=declarations(source);ck("same fourteen private declarations",old.length===14&&eq(old.map(m=>m[1]),now.map(m=>m[1])));
 for(let i=0;i<old.length;i++){const end=old[i+1]?.index??before.indexOf("end "+ns),body=before.slice(old[i].index,end);ck("whole inherited private "+old[i][1],source.slice(now[i].index,now[i].index+body.length)===body&&eq(H(body),Object.fromEntries(Object.entries(I.private_pins[i]).filter(([k])=>k!=="name"))));}
 ck("twelve utilities and two existing profiles",I.delta.private_utilities_literal===12&&I.delta.private_profiles_literal===2);
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ck("source imports literal",eq(imports(source),imports(before))&&eq(imports(source),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 ck("audit imports exact current module",eq(imports(audit),[ns]));
 ck("source namespace exact",eq([...source.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[ns])&&eq([...source.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[ns]));
 const flags=s=>[...s.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]);ck("source options literal",eq(flags(source),flags(before)));ck("strict source options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
 const banned=/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b/m;ck("no prohibited proof construction",!banned.test(source)&&!banned.test(audit));
 const ms=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],es=[...audit.matchAll(/^example\b/gm)];
 ck("exact two public endpoints",ms.length===2&&eq(ms.map(m=>ns+"."+m[1]),b.endpoints)&&eq(b.endpoints,I.delta.new_public_endpoints));
 ck("exact two complete imported examples",es.length===2&&b.full_type_count===2&&b.explicit_imported_types===2);
 const raw=s=>m=>s.slice(m.index+m[0].length,s.indexOf(":=",m.index+m[0].length)),publicTypes=ms.map(raw(source)),auditTypes=es.map(raw(audit));
 const callers=type=>{let depth=0,start=-1;const names=[];for(let i=0;i<type.length;i++){const c=type[i];if(c===":"&&depth===0)break;if(c==="("){if(depth===0)start=i+1;depth++;}else if(c===")"){depth--;if(depth===0){const group=type.slice(start,i),colon=group.indexOf(":");if(colon<0)throw Error("Untyped explicit binder");names.push(...group.slice(0,colon).trim().split(/\s+/));}}}return names;};
 for(let i=0;i<2;i++){const e=b.endpoints[i],p=publicTypes[i],a=auditTypes[i];ck("raw source/audit equality "+e,p===a);ck("full public map "+e,p.trim()===b.full_public_types[e]);ck("full expanded map "+e,a.trim()===b.full_expanded_types[e]);ck("raw public map "+e,p===b.raw_public_types[e]);ck("raw expanded map "+e,a===b.raw_expanded_types[e]);ck("exact caller vector "+e,eq(callers(p),b.argument_order[e]));ck("exact caller count "+e,callers(p).length===b.explicit_argument_counts[e]);ck("fully applied imported call "+e,audit.includes("exact "+e+" "+b.argument_order[e].join(" ")+"\n"));ck("raw complete type pin "+e,eq(H(p),b.endpoint_records[i].raw_type_pin));ck("trimmed complete type pin "+e,eq(H(p.trim()),b.endpoint_records[i].full_type_pin));}
 ck("caller counts eleven/nine",eq(b.endpoints.map(e=>b.explicit_argument_counts[e]),[11,9]));
 const commands=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);ck("exact source axiom commands",eq(commands(source),b.endpoints));ck("exact audit axiom commands",eq(commands(audit),b.endpoints));ck("source axiom commands after namespace",source.indexOf("#print axioms")>source.lastIndexOf("end "+ns));
 const first=norm(publicTypes[0]),second=norm(publicTypes[1]);
 ck("generic premise current canonical row",first.includes("(hcanon:Canonical(orbit196k)dW)")&&first.includes("(hW:5≤W)")&&first.includes("(hj:j≤1)")&&first.includes("(h0:columnSumdW0=5)")&&first.includes("(h1:columnSumdW1=1)")&&first.includes("(h2:columnSumdW2=18)")&&first.includes("(h3:columnSumdW3=4+5*j)"));
 ck("frontier premise current canonical row",second.includes("(hcanon:Canonical(orbit196k)dW)")&&second.includes("(hW:5≤W)")&&second.includes("(h0:columnSumdW0=10)")&&second.includes("(h1:columnSumdW1=3)")&&second.includes("(h2:columnSumdW2=16)")&&second.includes("(h3:columnSumdW3=9)"));
 ck("generic strict predecessor clock",first.includes("(k-1)<k∧∃p:Nat→Nat,"));
 ck("both adjacent strict clocks",second.includes("(k-2)<(k-1)∧(k-1)<k∧"));
 ck("one correlated existential j",second.includes("∃pq:Nat→Nat,∃j:Nat,j≤1∧")&&(second.match(/∃j:Nat/g)||[]).length===1);
 const cases=[{label:"generic p",type:first,v:"p",clock:"k-1",to:"d",cols:"[2,10,18,11+3*j]",low:"[0,0,1,1,1]",high:"[0,1,1,1,1-j]"},{label:"frontier p",type:second,v:"p",clock:"k-1",to:"d",cols:"[5,1,18,4+5*j]",low:"[0,0,0,1,j]",high:"[0,0,1,0,0]"},{label:"frontier q",type:second,v:"q",clock:"k-2",to:"p",cols:"[2,10,18,11+3*j]",low:"[0,0,1,1,1]",high:"[0,1,1,1,1-j]"}];
 for(const x of cases){const p="columnSum"+x.v+"W",s=x.type;ck(x.label+" exact canonical clock",s.includes("Canonical(orbit196("+x.clock+"))"+x.v+"W"));ck(x.label+" admissible",s.includes("AdmissibleW("+p+")"));ck(x.label+" nongrowing carry",s.includes("carry("+p+")W=0"));ck(x.label+" exact next width",s.includes("nextWidth("+p+")W=W"));ck(x.label+" all-column same-row join",s.includes("(∀i:Nat,i<W→nextColumns("+p+")Wi=columnSum"+x.to+"Wi)"));ck(x.label+" complete columns",s.includes("["+[0,1,2,3].map(i=>p+i).join(",")+"]="+x.cols));ck(x.label+" five low ports",s.includes("["+[0,1,2,3,4].map(i=>"carry("+p+")"+i).join(",")+"]="+x.low));ck(x.label+" five high ports",s.includes("["+["W","(W-1)","(W-2)","(W-3)","(W-4)"].map(i=>"carry("+p+")"+i).join(",")+"]="+x.high));}
 ck("generic same p lift called at k-1",source.includes("actual196_five_one_eighteen_four_plus_five_incoming (k-1) W j p hcanP hW hj"));
 ck("both clocks normalize original predecessor",source.includes("using hcanQRaw")&&source.includes("using hstrictQRaw")&&(source.match(/simpa only \[Nat\.sub_sub,Nat\.reduceAdd\]/g)||[]).length===2);
 for(const [p,pin]of Object.entries(I.actual_readbacks))ck("actual whole core readback "+p,eq(H(I.core_files[p]),pin));
 ck("source-only review boundary",b.native_acceptance===false&&b.genuine_independent_review===false&&b.original196_status==="UNDECIDED");
 return {schema:"p196-actual-incoming-author-source-checks-v1",passed:checks.length,failed:0,checks,public_endpoint_count:2,explicit_imported_types:2,caller_counts:[11,9],private_utilities_preserved:12,private_profiles_preserved:2,source_frames:2,lean_processes:0,native_processes:0,finite_enumerations:0,original_requests:0,original_parser_invocations:0,opaque_payload_reads:0,accepted_proof_replays:0,ref_mutations:0,qualification:"Source identity, API completeness, exact witness/clock statement structure and inherited-body preservation only. No Lean acceptance is asserted."};
}
