function reviewOddRepair(H,input){
 const {source:s,delta:d,audit,log}=input,checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const C=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const pinEq=(s,p)=>{const f=H.fingerprint(s);return f.bytes===p.bytes&&f.sha256===p.sha256&&f.git_blob_sha1===p.git_blob_sha1;};
 const apply=(raw,edits,inverse=false)=>{for(const e of inverse?[...edits].reverse():edits){const a=inverse?e.after:e.before,b=inverse?e.before:e.after;if(raw.split(a).length!==2)throw Error("Nonunique "+e.label);raw=raw.replace(a,b);}return raw;};
 C("Current exact source",pinEq(s,d.current));C("Unchanged complete full audit",pinEq(audit,d.unchanged_full_audit));C("Original complete compiler log",pinEq(log,d.failure.full_log));
 const old=apply(s,d.edits,true);C("Original failed source reconstructed exactly",pinEq(old,d.baseline));C("Whole forward delta",apply(old,d.edits)===s);C("Exactly four repair spans",d.edits.length===4);
 const decls=raw=>{const starts=[...raw.matchAll(/^(private )?(theorem|def|abbrev) (\w+)/gm)];return starts.map((m,i)=>{const end=starts[i+1]?.index??raw.indexOf("#check",m.index);const text=raw.slice(m.index,end<0?raw.length:end);const at=text.indexOf(":=");return{name:m[3],private:!!m[1],header:text.slice(0,at),body:text.slice(at)};});};
 const od=decls(old),nd=decls(s);C("All18 declarations and headers exact",od.length===18&&eq(od.map(x=>[x.name,x.private,x.header]),nd.map(x=>[x.name,x.private,x.header])));
 const changed=od.filter((x,i)=>x.body!==nd[i].body).map(x=>x.name);C("Only two original private proof bodies differ",eq(changed,["endpoint_row","physical_odd_corridor"])&&nd.filter(x=>changed.includes(x.name)).every(x=>x.private));
 C("All16 other bodies exact",od.filter((x,i)=>x.body===nd[i].body).length===16);
 const body=nd.find(x=>x.name==="endpoint_row").body;
 C("Endpoint cases derived from original10..18 bounds",body.includes("q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨")&&body.includes("q=15 ∨ q=16 ∨ q=17 ∨ q=18 := by omega"));
 C("Existing three bit bounds drive exact substitutions",["a aBound","r rBound","rho rhoBound"].every(x=>body.includes("rcases bounded_bit "+x+" with rfl | rfl")));
 C("No new finite quantified decide in endpoint body",!body.includes("Fin ")&&!body.includes("decide")&&body.includes("simp_all"));
 C("C high alias exposed before rewrite",d.edits[1].after.includes("change 10≤C c at highRow")&&d.edits[1].after.includes("rw [cForm] at highRow"));
 C("C odd alias exposed before rewrite",d.edits[2].after.includes("change C c%2=1 at oddRow")&&d.edits[2].after.includes("rw [cForm] at oddRow"));
 C("Endpoint C alias exposed before rewrite",d.edits[3].after.startsWith("    change C b=9\n    rw [endpointC]"));
 const query=raw=>raw.split("\n").filter(x=>/^#(check|print axioms)/.test(x));C("Original four source theorem and axiom queries exact",query(s).length===4&&eq(query(s),query(old)));
 C("Full literal audit has exact four queries",query(audit).length===4);
 const select=(raw,re)=>raw.split("\n").filter(x=>re.test(x));C("Imports and options unchanged",eq(select(s,/^(import |set_option )/),select(old,/^(import |set_option )/)));
 C("No placeholder axioms or native_decide in candidate",!/^\s*(axiom|opaque)\s/m.test(s)&&!(/\b(sorry|admit|native_decide)\b/.test(s)));
 C("Original measured compile sites bound",["137:","223:","224:","320:"].every(x=>log.includes(x))&&d.failure.run===52854299600&&d.failure.whole_seconds==="36.485418422");
 return{checks,original_source:old,changed};
}
