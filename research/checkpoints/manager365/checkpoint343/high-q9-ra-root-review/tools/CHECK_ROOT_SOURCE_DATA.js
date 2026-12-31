function check(I,M){
 const {H,P}=Function(I.helper)(), A=JSON.parse(I.api),checks=[];
 const ck=(id,pass,details={})=>checks.push({id,pass:!!pass,...details});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const clean=s=>s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
 const byPin={};for(const e of M.inputs){ck("input/"+e.key,same(H.ident(I[e.key]),e.identity));byPin[e.identity.git_blob]=I[e.key];}
 const all=[...A.own_declarations,...A.supplied_and_used_contracts],contracts=[];
 for(const c of all){const got=P.apiDecl(byPin[c.owner],c.name,c.owner);contracts.push(got);for(const field of Object.keys(got))ck("contract/"+c.qualified+"/"+field,same(got[field],c[field]));}
 ck("contracts/count",all.length===41);ck("own/count",A.own_declarations.length===18);
 const own=A.own_declarations,publicOwn=own.filter(x=>!x.header.startsWith("private "));
 ck("private/count",own.length-publicOwn.length===13);ck("public/count",publicOwn.length===5);
 for(const c of A.literal_private_copies){const local=P.apiDecl(I.source,c.name,A.selected.git_blob||H.ident(I.source).git_blob);const donor=P.apiDecl(byPin[c.owner.git_blob],c.name,c.owner.git_blob);ck("literal-private/"+c.name,clean(local.declaration)===clean(donor.declaration)&&clean(local.declaration)===c.declaration&&same(H.ident(c.declaration),c.identity));}
 const pub=P.assertionBlocks(I.public),full=P.assertionBlocks(I.full),primary=P.assertionBlocks(I.high_full),secondary=P.assertionBlocks(I.old_a_full);
 function stats(B){let args=0,body=0,terminal=0;for(const b of B){const x=P.scanLean(b),r=x.slice(x.indexOf("example")+7).trim();args+=P.binderArgs(r.slice(0,P.topColon(r))).length;const p=x.slice(x.indexOf(":=")+2);if(/\brfl\b/.test(p)||/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(p))body++;if(/exact\s+(?:Iff\.)?rfl\s*$/.test(x))terminal++;}return {assertions:B.length,arguments:args,complete_body_assertions:body,terminal_exact_rfl_subset:terminal};}
 ck("audit/public-counts",same(stats(pub),A.counts.public),{actual:stats(pub)});
 ck("audit/full-counts",same(stats(full),A.counts.full),{actual:stats(full)});
 for(let n=0;n<publicOwn.length;n++){const e=P.publicExample(publicOwn[n]);ck("audit/own/"+publicOwn[n].name,norm(pub[n])===norm(e));ck("audit/full-own/"+publicOwn[n].name,full.some(b=>norm(b)===norm(e)));}
 ck("audit/primary-count",primary.length===374);
 for(let n=0;n<primary.length;n++)ck("audit/primary-literal/"+n,full[n]===primary[n]);
 let common=0,added=0;for(let n=0;n<secondary.length;n++){const e=norm(secondary[n]);if(primary.some(b=>norm(b)===e))common++;else{added++;ck("audit/secondary-retained/"+n,full.some(b=>norm(b)===e));}}
 ck("audit/union",common===303&&added===24&&full.length===primary.length+added+publicOwn.length,{common,added});
 const preNames=[...P.scanLean(I.predecessor_source).matchAll(/^(?:private )?(?:def|theorem)\s+([A-Za-z_][A-Za-z_0-9']*)/gm)].map(m=>m[1]);
 ck("predecessor/count",preNames.length===17);
 for(const n of preNames)ck("predecessor/literal/"+n,clean(P.apiDecl(I.predecessor_source,n,"old").declaration)===clean(P.apiDecl(I.source,n,"new").declaration));
 const ext=JSON.parse(I.source_extension);let forward=I.predecessor_source;for(const op of ext.operations){ck("extension/unique-forward/"+ext.operations.indexOf(op),forward.split(op.before).length===2);forward=forward.replace(op.before,op.after);}ck("extension/forward",forward===I.source);
 let back=I.source;for(const op of ext.operations.slice().reverse()){ck("extension/unique-reverse/"+ext.operations.indexOf(op),back.split(op.after).length===2);back=back.replace(op.after,op.before);}ck("extension/reverse",back===I.predecessor_source);
 const top=own.find(c=>c.name==="high_nine_ra_from_older_history"),addedDecl=own.find(c=>c.name==="high_nine_prior_digit");
 ck("original17/names",same(top.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]));
 ck("original17/whole-first",top.type.trim().startsWith("EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧"));
 ck("added/arity",addedDecl.arity===13);
 ck("added/whole-first",addedDecl.type.trim().startsWith("HighNineRAData L W P a r u v q h p g s ∧"));
 ck("added/explicit-guard",addedDecl.type.includes("u s = 1 → r s = 0 →"));
 const src=P.scanLean(I.source);ck("source/no-forbidden",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(src));
 ck("source/imports",same([...src.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1].trim()),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineGate","P196.Direct196Nongrowth.TwoEntryTenNineAIncomingGate"]));
 for(const c of publicOwn)ck("source/axiom-query/"+c.name,new RegExp("^#print axioms "+c.name+"\\s*$","m").test(src));
 return {schema:"p196.manager82.high_q9_ra_source_peer.v1",status:"SOURCE_DATA_REVIEW_ONLY_UNCOMPILED",source:H.ident(I.source),public:H.ident(I.public),full:H.ident(I.full),counts:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},audit_counts:{public:stats(pub),full:stats(full)},contracts,mathematical_review_boundary:"Root independently reviewed the17 unchanged predecessor declarations. Root suggested the new high_nine_prior_digit identity; separate narrow reviewer295 must assess that endpoint independently.",checks,failed:checks.filter(x=>!x.pass),execution:{lean:false,native:false,scalar_enumeration:false,source_data_only:true},limitations:["No compilation or emitted axiom-list evidence.","No original196 high-phase occurrence or global closure.","Complete audit-body count230 includes224 terminal rfl cases plus6 other complete body assertions."]};
}