function verify(A){
 const H=new Function(A.hash_helper+";return{utf8,sha256,gitBlob};")();
 const P=new Function(A.parser+";return{decl,compact};")();
 const checks=[]; const check=(label,ok,data)=>{checks.push({label,ok:!!ok,...(data===undefined?{}:{data})});if(!ok)throw Error(label);};
 const pin=r=>{const b=H.utf8(r);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
 for(const k of["oldSource","oldAudit","newSource","newAudit","donor"]){const p=pin(A[k].raw);for(const f of["git_blob","bytes","sha256"])check(k+" identity "+f,p[f]===A[k].pin[f]);}
 const old=A.oldSource.raw,now=A.newSource.raw,op=A.oldPrivate,np=A.newPrivate;
 check("one original private block",old.split(op).length===2);
 check("one selected private block",now.split(np).length===2);
 check("exact forward text delta",old.replace(op,np)===now);
 check("exact inverse text delta",now.replace(np,op)===old);
 check("entire audit literal",A.oldAudit.raw===A.newAudit.raw);
 const before=P.decl(old,"private theorem two_third_profiles");
 const after=P.decl(now,"private theorem two_third_profiles");
 const donor=P.decl(A.donor.raw,"theorem two_third_of_backward_data");
 check("private full header unchanged",before.header===after.header);
 check("nine target binders",after.names.join(",")==="x,y,v,z,hn,kn,jn,hdata,hz");
 check("nine existing donor binders",donor.names.join(",")==="x,y,v,w,hn,kn,jn,hd,hforward");
 const ren=s=>P.compact(s.replace(/\bw\b/g,"z").replace(/\bhd\b/g,"hdata").replace(/\bhforward\b/g,"hz").replace(/OuterElevenThirdColumn\./g,""));
 check("donor complete input domain matches",ren(donor.domain)===P.compact(after.domain));
 check("donor complete result matches",ren(donor.result)===P.compact(after.result));
 const exact="by\n  exact P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix.two_third_of_backward_data\n    x y v z hn kn jn hdata hz";
 check("selected proof is solely nine-argument donor application",after.body.trim()===exact);
 for(const n of A.publics){const a=P.decl(old,"theorem "+n),b=P.decl(now,"theorem "+n);check(n+" header literal",a.header===b.header);check(n+" body literal",a.body===b.body);}
 check("transitive forward import retained",now.includes("import P196.Direct196Nongrowth.K3NotNinePredecessorRefinement"));
 check("predecessor imports forward",A.previousSource.raw.includes("import P196.Direct196Nongrowth.K3NotNineForwardRefinement"));
 check("forward imports exact donor module",A.forwardSource.raw.includes("import P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix"));
 check("builder input reuses exact selected private",A.selectedInputPrivate===np);
 check("no scalar proof remains in selected private",!/\bomega\b|\brcases\b/.test(after.body));
 return{schema:"third-projection-reuse-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,typedBindings:9,details:checks,source:A.newSource.pin,audit:A.newAudit.pin,parentPeer:A.parentPeer,scope:"Exact single-private-proof reuse delta only; old389 review reused, no arithmetic/classification replay.",comparisons:1,native:0,sourceChangesOutsidePrivate:0,auditChanges:0,donorNativeAdmissionHeld:false};
}