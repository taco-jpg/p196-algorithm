function checkThreeStep(I,H){
 const checks=[],ck=(name,passed)=>{checks.push({name,passed:!!passed});if(!passed)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
 const s=I.source,a=I.audit,o=I.baseline,oa=I.baseline_audit,b=I.bindings,d=I.delta,ns=b.module;
 ck("baseline source identity",eq(H(o),d.baseline.source));ck("baseline audit identity",eq(H(oa),d.baseline.audit));
 ck("current source identity",eq(H(s),d.after.source)&&eq(H(s),b.source_pin));ck("current audit identity",eq(H(a),d.after.audit)&&eq(H(a),b.audit_pin));
 ck("actual source parent",I.core_metadata.parents.length===1&&I.core_metadata.parents[0].sha===I.baseline_metadata.sha&&d.baseline.commit===I.baseline_metadata.sha);
 ck("actual source tree",I.core_metadata.tree.sha===I.core_tree);ck("actual baseline tree",I.baseline_metadata.tree.sha===d.baseline.tree);
 ck("all source origins bound",b.source_origin_commit===I.core_metadata.sha&&b.audit_origin_commit===I.core_metadata.sha&&b.reviewed_snapshot_commit===I.core_metadata.sha);
 const frames=(label,old,now,fs)=>{let f=old;for(const x of fs){ck(label+" unique forward "+x.id,f.split(x.before).length===2);f=f.replace(x.before,x.after);}ck(label+" full forward",f===now);let r=now;for(const x of [...fs].reverse()){ck(label+" unique inverse "+x.id,r.split(x.after).length===2);r=r.replace(x.after,x.before);}ck(label+" full inverse",r===old);};
 frames("source",o,s,d.source_frames);frames("audit",oa,a,d.audit_frames);ck("exact five reversible frames",d.source_frames.length===4&&d.audit_frames.length===1);
 const privateDecls=x=>[...x.matchAll(/^private (?:def|theorem) ([A-Za-z0-9_]+)\b/gm)],old=privateDecls(o),now=privateDecls(s);
 ck("fourteen inherited private names",old.length===14&&eq(old.map(x=>x[1]),now.slice(0,14).map(x=>x[1])));
 ck("one direct profile added",now.length===15&&now[14][1]==="incoming_two_ten_eighteen_eleven_plus_three_profile");
 for(let i=0;i<old.length;i++){const end=old[i+1]?.index??o.indexOf("/--",old[i].index),body=o.slice(old[i].index,end).trimEnd();ck("literal private "+old[i][1],s.slice(now[i].index,now[i].index+body.length)===body);}
 const oldPublic=o.slice(o.indexOf("\n/-- A current [5"),o.indexOf("\nend "+ns));ck("both whole previous public proofs literal",oldPublic.length>4000&&s.includes(oldPublic));
 const imports=x=>[...x.matchAll(/^import (.+)$/gm)].map(m=>m[1]),flags=x=>[...x.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]);
 ck("source imports literal",eq(imports(s),imports(o)));ck("audit imports exact module",eq(imports(a),[ns]));ck("source options literal",eq(flags(s),flags(o)));
 ck("strict options present",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&a.includes("set_option autoImplicit false")&&a.includes("set_option Elab.async false"));
 ck("single namespace exact",eq([...s.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[ns])&&eq([...s.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[ns]));
 const banned=/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b/m;ck("proof construction boundary",!banned.test(s)&&!banned.test(a));
 const ms=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],es=[...a.matchAll(/^example\b/gm)],raw=(text,m)=>text.slice(m.index+m[0].length,text.indexOf(":=",m.index+m[0].length));
 const ps=ms.map(m=>raw(s,m)),as=es.map(m=>raw(a,m)),oms=[...o.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],oas=[...oa.matchAll(/^example\b/gm)];
 ck("exact four exported endpoints",ms.length===4&&eq(ms.map(m=>ns+"."+m[1]),b.endpoints));ck("exact four full imported examples",es.length===4&&b.full_type_count===4&&b.explicit_imported_types===4);
 const callers=type=>{let depth=0,start=-1;const names=[];for(let i=0;i<type.length;i++){const c=type[i];if(c===":"&&depth===0)break;if(c==="("){if(depth===0)start=i+1;depth++;}else if(c===")"){depth--;if(depth===0){const group=type.slice(start,i),colon=group.indexOf(":");if(colon<0)throw Error("Untyped binder");names.push(...group.slice(0,colon).trim().split(/\s+/));}}}return names;};
 for(let i=0;i<4;i++){const e=b.endpoints[i],p=ps[i],t=as[i];ck("whole source audit type "+e,p===t);ck("full public map "+e,p.trim()===b.full_public_types[e]);ck("full expanded map "+e,t.trim()===b.full_expanded_types[e]);ck("raw public map "+e,p===b.raw_public_types[e]);ck("raw expanded map "+e,t===b.raw_expanded_types[e]);ck("caller vector "+e,eq(callers(p),b.argument_order[e]));ck("caller count "+e,callers(p).length===b.explicit_argument_counts[e]);ck("full imported application "+e,a.includes("exact "+e+" "+b.argument_order[e].join(" ")+"\n"));ck("raw type pin "+e,eq(H(p),b.endpoint_records[i].raw_type_pin));ck("full type pin "+e,eq(H(p.trim()),b.endpoint_records[i].full_type_pin));if(i<2){ck("prior public type literal "+e,p===raw(o,oms[i]));ck("prior audit type literal "+e,t===raw(oa,oas[i]));}}
 ck("caller counts 11 9 11 9",eq(b.endpoints.map(e=>b.explicit_argument_counts[e]),[11,9,11,9]));
 const prints=x=>[...x.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);ck("four source axiom commands",eq(prints(s),b.endpoints));ck("four audit axiom commands",eq(prints(a),b.endpoints));
 const ts=ps.map(norm),third=ts[2],fourth=ts[3];
 ck("new generic canonical premise",third.includes("(hcanon:Canonical(orbit196k)dW)")&&third.includes("(hW:5≤W)")&&third.includes("(hj:j≤1)"));
 ck("new generic complete current row",third.includes("(h0:columnSumdW0=2)")&&third.includes("(h1:columnSumdW1=10)")&&third.includes("(h2:columnSumdW2=18)")&&third.includes("(h3:columnSumdW3=11+3*j)"));
 ck("new generic strict clock",third.includes("(k-1)<k∧∃p:Nat→Nat,"));
 ck("three-step canonical premise",fourth.includes("(hcanon:Canonical(orbit196k)dW)")&&fourth.includes("(hW:5≤W)"));
 ck("three-step complete current row",fourth.includes("(h0:columnSumdW0=10)")&&fourth.includes("(h1:columnSumdW1=3)")&&fourth.includes("(h2:columnSumdW2=16)")&&fourth.includes("(h3:columnSumdW3=9)"));
 ck("three adjacent strict clocks",fourth.includes("(k-3)<(k-2)∧(k-2)<(k-1)∧(k-1)<k∧"));
 ck("same three witnesses and one common j",fourth.includes("∃pqr:Nat→Nat,∃j:Nat,j≤1∧")&&(fourth.match(/∃j:Nat/g)||[]).length===1);
 const rowA={cols:"[5,1,18,4+5*j]",low:"[0,0,0,1,j]",high:"[0,0,1,0,0]"},rowB={cols:"[2,10,18,11+3*j]",low:"[0,0,1,1,1]",high:"[0,1,1,1,1-j]"},rowC={cols:"[1,5,9,5+2*j]",low:"[0,0,0,0,0]",high:"[0,0,0,0,1-j]"};
 const cases=[{label:"generic p",type:ts[0],v:"p",clock:"k-1",to:"d",...rowB},{label:"two-step p",type:ts[1],v:"p",clock:"k-1",to:"d",...rowA},{label:"two-step q",type:ts[1],v:"q",clock:"k-2",to:"p",...rowB},{label:"new generic p",type:third,v:"p",clock:"k-1",to:"d",...rowC},{label:"three-step p",type:fourth,v:"p",clock:"k-1",to:"d",...rowA},{label:"three-step q",type:fourth,v:"q",clock:"k-2",to:"p",...rowB},{label:"three-step r",type:fourth,v:"r",clock:"k-3",to:"q",...rowC}];
 for(const x of cases){const p="columnSum"+x.v+"W",z=x.type;ck(x.label+" canonical clock",z.includes("Canonical(orbit196("+x.clock+"))"+x.v+"W"));ck(x.label+" admissible",z.includes("AdmissibleW("+p+")"));ck(x.label+" zero carry",z.includes("carry("+p+")W=0"));ck(x.label+" exact next width",z.includes("nextWidth("+p+")W=W"));ck(x.label+" all-column join",z.includes("(∀i:Nat,i<W→nextColumns("+p+")Wi=columnSum"+x.to+"Wi)"));ck(x.label+" four columns",z.includes("["+[0,1,2,3].map(i=>p+i).join(",")+"]="+x.cols));ck(x.label+" five low ports",z.includes("["+[0,1,2,3,4].map(i=>"carry("+p+")"+i).join(",")+"]="+x.low));ck(x.label+" five high ports",z.includes("["+["W","(W-1)","(W-2)","(W-3)","(W-4)"].map(i=>"carry("+p+")"+i).join(",")+"]="+x.high));}
 const newPrivate=s.slice(now[14].index,s.indexOf("/--",now[14].index));ck("four zero-zero paired cells",(newPrivate.match(/:= ng_zero_zero/g)||[]).length===4);ck("four direct cell joins",(newPrivate.match(/\(ng_cell p L/g)||[]).length===4);
 ck("growing head 2 and input 11",newPrivate.includes("growing_head_small _ _ _ 2")&&newPrivate.includes("have hp0 : p 0 = 11 := by omega"));
 ck("symbolic 8 or 17 split",newPrivate.includes("have hp1Cases : p 1 = 8 ∨ p 1 = 17 := by omega"));
 ck("growing input 8 third forcing",newPrivate.includes("carry p (L-2) = 1 ∧ p 2 = 9 := by omega"));
 ck("fourth growing mod bound",newPrivate.includes("have _hmod : p 3%10 < 10 := Nat.mod_lt"));
 ck("growing input 17 reflected bound",newPrivate.includes("(17+carry p (L-2))%10 ≤ 8 := by omega"));
 ck("generic chooses actual predecessor",s.includes("incoming_two_ten_eighteen_eleven_plus_three_profile (columnSum p L) L j ha hL hj"));
 ck("composed reuses exact prior public frontier",s.includes("actual196_ten_three_sixteen_nine_clock_frontier k W d hcanon hW h0 h1 h2 h3"));
 ck("composed reuses q and correlated j",s.includes("actual196_two_ten_eighteen_eleven_plus_three_incoming (k-2) W j q hcanQ hW hj"));
 ck("same q columns feed new generic",s.includes("hq.1 hq.2.1 hq.2.2.1 hq.2.2.2"));
 ck("new clock normalizations present",s.includes("using hcanRRaw")&&s.includes("using hstrictRRaw")&&(s.match(/simpa only \[Nat\.sub_sub,Nat\.reduceAdd\]/g)||[]).length===4);
 for(const [path,pin]of Object.entries(I.actual_readbacks))ck("whole returned core "+path,eq(H(I.core_files[path]),pin));
 ck("source-only boundary",b.native_acceptance===false&&b.genuine_independent_review===false&&b.original196_status==="UNDECIDED");
 return {schema:"p196-three-step-author-source-checks-v1",passed:checks.length,failed:0,checks,public_endpoint_count:4,explicit_imported_types:4,caller_counts:[11,9,11,9],inherited_private_declarations:14,inherited_public_proofs:2,new_private_profiles:1,new_public_endpoints:2,source_frames:4,audit_frames:1,lean_processes:0,native_processes:0,finite_enumerations:0,original_requests:0,original_parser_invocations:0,opaque_payload_reads:0,accepted_proof_replays:0,ref_mutations:0,qualification:"Identity, complete type maps, precise witness/clock structure and source preservation checks. The arithmetic proof is authored but uncompiled; these checks do not assert Lean acceptance."};
}