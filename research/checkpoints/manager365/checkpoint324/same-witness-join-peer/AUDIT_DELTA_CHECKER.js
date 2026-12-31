
function check411AuditCorrection(originalPublic,originalFull,newPublic,newFull,H,E,R,X){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b)}),yes=(name,x)=>checks.push({name,pass:!!x});
 const line="open Direct196Nongrowth.TwoEntryTenEightExcludedExitJoin\n";
 const count=(s,t)=>s.split(t).length-1;
 eq("original public own-open absent",count(originalPublic,line),0);
 eq("original full own-open absent",count(originalFull,line),0);
 eq("selected public one exact own-open",count(newPublic,line),1);
 eq("selected full one exact own-open",count(newFull,line),1);
 eq("public exact one-line inverse",newPublic.replace(line,""),originalPublic);
 eq("full exact one-line inverse",newFull.replace(line,""),originalFull);
 eq("57-byte public delta",H.ident(newPublic).bytes-H.ident(originalPublic).bytes,57);
 eq("57-byte full delta",H.ident(newFull).bytes-H.ident(originalFull).bytes,57);
 eq("public insertion immediately after import",newPublic.indexOf(line),newPublic.indexOf("\n")+1);
 yes("public namespace before first assertion",newPublic.indexOf(line)<newPublic.search(/^example\b/m));
 const suffix=newPublic.replace(/^import[^\n]*\n/,"");
 yes("full exact corrected public tail",newFull.endsWith(suffix));
 eq("full namespace in appended public block",newFull.indexOf(line),newFull.length-suffix.length);
 const op=X(originalPublic),np=X(newPublic),of=X(originalFull),nf=X(newFull);
 eq("public complete inventory",np.length,4);eq("full complete inventory",nf.length,329);
 eq("public original count",np.length,op.length);eq("full original count",nf.length,of.length);
 for(let j=0;j<op.length;j++)eq("public complete assertion unchanged "+j,np[j],op[j]);
 for(let j=0;j<of.length;j++)eq("full complete assertion unchanged "+j,nf[j],of[j]);
 const queries=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim());
 eq("public queries literal",queries(newPublic),queries(originalPublic));
 eq("full queries literal",queries(newFull),queries(originalFull));
 eq("public explicit argument total",np.reduce((n,b)=>n+E.binderArgs(b.slice(7,R.topBoundary(b,"colon"))).length,0),29);
 eq("full explicit argument total",nf.reduce((n,b)=>n+E.binderArgs(b.slice(7,R.topBoundary(b,"colon"))).length,0),2601);
 eq("public two full bodies",np.filter(b=>/\brfl\b/.test(R.maskLeanPreservingLength(b))).length,2);
 const fullRfl=nf.filter(b=>/\brfl\b/.test(R.maskLeanPreservingLength(b))).length,structure=nf.filter(b=>!/\brfl\b/.test(R.maskLeanPreservingLength(b))&&b.includes("KFourUnitFourPreviousImageCore.SameIncomingDigits")&&b.includes("h.width, h.columns, h.carry_bounds, h.digits")).length;
 eq("full180 bodies",fullRfl+structure,180);
 return{schema:"p196.review392.join411.audit-correction-checks.v1",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,original:{public:H.ident(originalPublic),full:H.ident(originalFull)},selected:{public:H.ident(newPublic),full:H.ident(newFull)},classification:"One exact audit-only namespace opening. Original source/types/assertions/bodies/queries remain literal. Source inspection only, no Lean parser or compiler event."};
}

