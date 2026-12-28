export function check(T,I,H){
 const C=[],c=(name,ok)=>C.push({name,ok:Boolean(ok)}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),A=JSON.parse(T.api),S=T.source,U=T.audit,e=I.endpoint,n=e.split(".").pop(),f=I.frame;
 c("whole-source-pin",eq(H(S),A.source_pin));c("whole-audit-pin",eq(H(U),A.audit_pin));c("source-origin",A.source_origin_commit===I.source_commit&&A.audit_origin_commit===I.source_commit);
 c("whole-parent-pin",eq(H(T.parent),I.parent.pin));c("whole-chain-pin",eq(H(T.chain),I.chain.pin));
 c("one-public-one-imported",S.match(/^theorem /gm)?.length===1&&U.match(/^example/gm)?.length===1);
 c("three-explicit-imports",eq(S.match(/^import .+$/gm),I.expected_imports));
 c("no-proof-holes",!/^\s*(?:axiom|opaque)\b|\b(?:sorry|admit|native_decide)\b/m.test(S));
 const start=S.indexOf("theorem "+n)+8+n.length,r=S.slice(start,S.indexOf(":=",start)),ex=/^example([\s\S]*?):=\s*([A-Za-z0-9_.]+)([\s\S]*?)(?=^#print|^end)/m.exec(U);
 c("full-public-raw-and-trimmed",r===A.raw_public_types[e]&&r.trim()===A.full_public_types[e]);
 c("full-expanded-raw-and-trimmed",ex&&ex[1]===r&&ex[1]===A.raw_expanded_types[e]&&ex[1].trim()===A.full_expanded_types[e]&&ex[2]===e);
 c("both-complete-type-pins",eq(H(r),A.public_type_pins[e])&&ex&&eq(H(ex[1]),A.expanded_type_pins[e]));
 c("all-nine-explicit-arguments",ex&&eq(ex[3].trim().split(/\s+/),A.argument_order[e])&&A.argument_order[e].length===9);
 c("both-axiom-commands",S.includes("#print axioms "+e)&&U.includes("#print axioms "+e));
 c("one-type-frame-two-contract-occurrences",r.split(f.after).length===2&&S.split(f.after).length===3);
 c("whole12901-parent-type-exact-inverse",r.replace(f.after,f.before)===I.parent.raw&&H(I.parent.raw).bytes===12901&&H(r).bytes===12942);
 c("single-new-proof-frame",S.split(f.proofAfter).length===2);
 const part=t=>t.slice(t.indexOf("\ntheorem ")+1,t.indexOf("\nend ",t.indexOf("\ntheorem ")));
 const inverse=part(S).replace("theorem "+n,"theorem "+I.parent.theorem).split(f.after).join(f.before).replace(f.proofAfter,f.proofBefore);
 c("whole-parent-declaration-exact-inverse",inverse===part(T.parent));
 c("same-produced-witness",f.proofAfter.includes("⟨hclock,w0,aZ,bZ,cZ,tZ")&&f.proofAfter.includes("j0 bZ cZ w0 hcanW")&&f.proofAfter.includes("hselect,hbits,"));
 c("same-clock-and-width-normalization",f.proofAfter.includes("((k-10)-1) ((W-3)-1)")&&f.proofAfter.includes("simp only [Nat.sub_sub,Nat.reduceAdd]"));
 c("j-zero-parent-guard-forwarded",f.proofAfter.includes("(fun hj => (hselect hj).1)"));
 c("all-inherited-ports-returned",f.proofAfter.includes("hcanW,hadmW,hgW,hnextW,hjoinW,hpreW,hlowW,hhighW⟩"));
 return {schema:"p196-zero-arm-high-second-same-witness-author-checks-v1",checks:C,checks_passed:C.filter(x=>x.ok).length,checks_failed:C.filter(x=>!x.ok).length,native_acceptance:false};
}
