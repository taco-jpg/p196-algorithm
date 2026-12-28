return function check(input){
 const{H,U}=new Function(input.utilities+"return{H,U};")(),checks=[];
 const eq=(label,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({label,pass});if(!pass)throw Error(label);};
 const norm=s=>s.replace(/\s+/g," ").trim();
 for(const k of ["source","audit","foundation"]){const p=H.textPin(input[k]),q=input.expected[k];eq(k+" exact full body",[p.bytes,p.sha256,p.git_blob],[q.bytes,q.sha256,q.git_blob]);}
 const sig=U.signature(input.source,input.expected.endpoint);
 eq("fifteen exact arguments",sig.names,input.expected.names);
 const au=U.signature(input.audit.replace("example (u","theorem peer_audit (u"),"peer_audit");
 eq("full imported audit",norm(sig.source_type),norm(au.source_type));
 eq("Foundation-only import",input.source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]);
 eq("one public theorem",input.source.match(/^theorem /gm)?.length,1);
 eq("eight small private helpers",input.source.match(/^private theorem /gm)?.length,8);
 eq("no hole/custom axiom/unsafe",/\b(?:sorry|admit|axiom|unsafe)\b/.test(input.source+"\n"+input.audit),false);
 for(const[n,t]of Object.entries(input.apis))eq(n+" full reused API",U.signature(input.foundation,n).source_type,t);
 eq("two explicit column equalities",sig.groups.filter(x=>x.startsWith("(hUV")||x.startsWith("(hVR")).length,2);
 eq("no incoming bound premise",sig.names.includes("hIncoming"),false);
 eq("both correlated branches",sig.returnType.includes("carry r (L - i) = carry r (L - (i + 1))")&&sig.returnType.includes("v i + 20 = 2 * u i + 1"),true);
 eq("strict index retained",sig.binderText.includes("(hi : i < L)"),true);
 return{schema:"root370-range15-selected-peer-report-v1",status:"SOURCE_REVIEW_PASS_UNCOMPILED",checks,findings:input.findings,source:input.expected.source,audit:input.expected.audit,comparisons:1,failedComparisons:0,sourceEdits:0,native:0};
};