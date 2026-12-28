"use strict";
function checkExtension(T,E,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(x,y)=>JSON.stringify(canon(x))===JSON.stringify(canon(y)),J=n=>JSON.parse(T[n]);
 const src=T.source,audit=T.audit,api=J("api"),prov=J("provenance"),ext=J("extension"),parent=T.task42_source,donor=T.task19_source,accepted=J("task42_result"),union=J("provider_union");
 C("actual source parent accepted result",E.core.sha==="995456d3ac1d0a441ca8e0506ac0d738d0c8db3c"&&E.core.parents.length===1&&E.core.parents[0].sha==="d4647d321c6a3610e86044dc4cd0eb88052b145d");
 C("source full pin",eq(H(src),api.source_pin)&&api.source_origin_commit===E.core.sha);
 C("audit full pin",eq(H(audit),api.audit_pin)&&api.audit_origin_commit===E.core.sha);
 for(const [role,text]of [["source",src],["audit",audit]]){const leaf=E.sourceLeaves.find(r=>r.name===(role==="source"?"sources/TwoElevenNineOneIncoming.lean.txt":"sources/ImportedAudit.lean.txt")).leaf;C("actual original "+role+" leaf",leaf.sha===H(text).git_blob&&leaf.size===H(text).bytes&&leaf.type==="blob"&&leaf.mode==="100644");}
 C("source two accepted imports",eq([...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),prov.imported_suppliers.map(x=>x.module)));
 C("audit imports exact target",eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[api.module]));
 C("all proof bodies explicit",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(src+"\n"+audit)&&!/^opaque\s/gm.test(src));
 C("strict options retained",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"));
 function declarations(text){const ms=[...text.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)],o={};for(let i=0;i<ms.length;i++){let end=i+1<ms.length?ms[i+1].index:text.indexOf("\nend ",ms[i].index);if(end<0)end=text.length;o[ms[i][2]]=text.slice(ms[i].index,end).trimEnd();}return o;}
 const ds=declarations(src),dd=declarations(donor);
 C("ten exact accepted helper names",prov.literal_private_helper_count===10&&prov.literal_private_helpers.length===10);
 C("whole accepted helper donor",eq(H(donor),{bytes:prov.helper_donor.bytes,sha256:prov.helper_donor.sha256,git_blob:prov.helper_donor.git_blob}));
 for(const h of prov.literal_private_helpers){C("literal donor "+h.name,ds[h.name]===dd[h.name]);C("complete donor pin "+h.name,eq(H(ds[h.name]),{bytes:h.bytes,sha256:h.sha256,git_blob:h.git_blob}));}
 const pr=[...src.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>{const st=x.index+x[0].length,en=src.indexOf(":= by",st);return{ep:api.module+"."+x[1],raw:src.slice(st,en),name:x[1]};}),ar=[...audit.matchAll(/^example\b/gm)].map(x=>{const st=x.index+x[0].length,en=audit.indexOf(":= by",st);return{raw:audit.slice(st,en),call:audit.slice(en+5).match(/^\s*exact ([^\n]+)/)?.[1]};});
 C("four complete public endpoints",pr.length===4&&ar.length===4&&eq(pr.map(x=>x.ep),api.endpoints)&&api.explicit_imported_types===4);
 const bytes=[197,211,1007,4980],argCounts=[7,8,9,9];
 for(let i=0;i<4;i++){const p=pr[i],args=api.argument_order[p.ep];C("raw source audit "+p.ep,p.raw===ar[i].raw);C("raw maps "+p.ep,p.raw===api.raw_public_types[p.ep]&&p.raw===api.raw_expanded_types[p.ep]);C("trimmed maps "+p.ep,p.raw.trim()===api.full_public_types[p.ep]&&p.raw.trim()===api.full_expanded_types[p.ep]);C("type bytes "+p.ep,H(p.raw).bytes===bytes[i]);C("exact imported caller "+p.ep,ar[i].call===p.ep+" "+args.join(" ")&&args.length===argCounts[i]&&api.explicit_argument_counts[p.ep]===args.length);}
 C("source axiom commands all4",eq([...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.endpoints));
 C("audit axiom commands all4",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.endpoints));
 C("accepted Task42 exact result identity",accepted.transcript_valid===true&&accepted.checks_failed===0&&accepted.accepted_module_count===1&&accepted.accepted_endpoint_count===8&&eq(H(T.task42_result),prov.imported_suppliers[1].accepted_result_pin));
 const pa=accepted.accepted_authority[0];C("accepted Task42 same source",eq(H(parent),prov.imported_suppliers[1].source_pin)&&pa.source_origin.commit===prov.imported_suppliers[1].source_commit&&pa.source_origin.sha256===H(parent).sha256);
 const row=union.providers.find(x=>x.module===prov.imported_suppliers[0].module);C("accepted Task19 exact supplier",row.acceptance.record.status==="STANDALONE_ACCEPTED_MODULE"&&row.acceptance.record.source_sha256===H(donor).sha256&&row.acceptance.record.endpoints.includes(row.module+".actual196_two_eleven_nine_incoming")&&row.accepted_proof_replay_allowed===false);
 const parentName=ext.parent_endpoint.split(".").at(-1),pm=parent.match(new RegExp("^theorem "+parentName+"\\b","m")),pst=pm.index+pm[0].length,pend=parent.indexOf(":= by",pst),pt=parent.slice(pst,pend);
 C("entire3981 parent type retained",pt===ext.parent_raw_type&&H(pt).bytes===3981);
 C("entire4980 target type",pr[3].raw===ext.current_raw_type&&H(pr[3].raw).bytes===4980);
 C("one999 reversible insertion",pt.split(ext.before).length-1===1&&pt.replace(ext.before,ext.after)===pr[3].raw&&pr[3].raw.replace(ext.after,ext.before)===pt&&H(ext.after).bytes-H(ext.before).bytes===999);
 const last=ds[pr[3].name],ob=last.match(/obtain ⟨([\s\S]*?)⟩ :=/)[1].split(",").map(x=>x.trim()),ex=last.match(/exact ⟨([\s\S]*?)⟩\s*$/)[1].split(",").map(x=>x.trim());
 C("37 complete old proof fields retained",ob.length===37&&eq(ex.slice(0,37),ob));
 C("13 exact new proof fields appended",eq(ex.slice(37),["hW8","hclockR","hkR","hstepT","t","hcanT","haT","hngT","hnextT","hjoinT","hpreT","hlowT","hhighT"]));
 C("same actual r passed to new incoming",last.includes("(((k-1)-1)-1) (W-1) r hcanR (by omega) hr.1 hr.2.1 hr2 hr3"));
 C("full same-r join retained in result",ext.after.includes("nextColumns (columnSum t (W-1)) (W-1) i = columnSum r (W-1) i"));
 C("new full width clock canonical fields",ext.after.includes("Canonical (orbit 196 ((((k-1)-1)-1)-1)) t (W-1)")&&ext.after.includes("10 ≤ (((k-1)-1)-1)")&&ext.after.includes("8 ≤ W-1"));
 const first=ds[pr[0].name],incoming=ds[pr[2].name],width=ds.two_eleven_nine_one_width_eight;
 C("nongrowth ruled out by accepted outer bound",first.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng"));
 C("physical fourth exact remainder bound",first.includes("growing_emission p L 3")&&first.includes("hp2,hl3,hc1")&&first.includes("Nat.mod_lt (p 3)"));
 C("actual bound uses all same columns",ds[pr[1].name].includes("actual_predecessor k W d hk hcanon hW")&&[0,1,2,3].every(i=>ds[pr[1].name].includes("hjoin "+i)));
 C("same original physical scalar equations",incoming.includes("two_eleven_nine_one_fourth_scalar s x a b hs hx hab hbb haq hbq hfour")&&incoming.includes("rw [h3] at hfour"));
 C("wrapped branch ruled out on same p",incoming.includes("(k-1) W p hcanP (by omega) hp.1 hp.2.1 hp2")&&incoming.includes("columnSum p W 3 = 10"));
 C("width6 reflected9 equals1",width.includes("W = 6 ∨ W = 7")&&width.includes("ha.2.2.2.1 2")&&width.includes("(9 : Nat) = 1"));
 C("width7 odd middle contradiction",width.includes("ha.2.2.2.2 3")&&width.includes("(1 : Nat)%2 = 0"));
 C("clock bound from same predecessor",incoming.includes("canonical_clock_width_upper (k-1) W p hcanP"));
 const scalar1=[],scalar2=[];
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)if(b===Math.floor((x+c)/10)&&14===(x+a)%10+(4+9*a+b)%10)scalar1.push([x,a,b,c]);
 for(let s=0;s<=1;s++)for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(a===Math.floor((x+s)/10)&&Math.floor((x+b)/10)===1&&1+10*(a+1)===2*x+s+b)scalar2.push([s,x,a,b]);
 C("new third scalar complete support",eq(scalar1,[[9,0,1,1]]));
 C("new fourth scalar complete support",eq(scalar2,[[0,10,1,1],[1,10,1,0]]));
 for(const r of E.references)C("whole current input "+r.id,eq(H(T[r.id]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 return{schema:"p196-two-eleven-nine-one-root-independent-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,new_scalar_support:{one_five_fourteen_third:scalar1,two_eleven_nine_one_fourth:scalar2},old_suites_replayed:0,original_requests:0,parser_invocations:0,native_processes:0,accepted_proof_replays:0};
}
module.exports={checkExtension};
