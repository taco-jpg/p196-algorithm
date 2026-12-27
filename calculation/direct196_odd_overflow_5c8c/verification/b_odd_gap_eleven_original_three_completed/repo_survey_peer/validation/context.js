function(){
 const c=load("JCustody3:Candidate"),d=load("JCustody3:Descriptor"),p=load("JCustody3:Policy"),e=load("JCustody3:Execution");
 const check=eval("("+load("JCustody3:CheckSource")+")"),stable=eval("("+load("JCustody3:CanonSource")+")");
 const A=eval("("+load("Fifteen0111:Source:ascii_integrity.js")+")")(),U=eval("("+load("FreshIntegritySource")+")")();
 const H=s=>/[^\x00-\x7f]/.test(s)?U:A,hash=s=>H(s).sha256(s),body=n=>load("JCustody3:Body:"+c.V+"/original/"+n),read=n=>JSON.parse(body(n)),eq=(a,b)=>stable(a)===stable(b);
 return {c,d,p,e,check,stable,H,hash,body,read,eq,A,U};
}
