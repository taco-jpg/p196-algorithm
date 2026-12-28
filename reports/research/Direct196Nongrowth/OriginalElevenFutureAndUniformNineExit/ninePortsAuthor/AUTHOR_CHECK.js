return function check(input) {
 const {H,U}=new Function(input.utilities+"return{H,U};")(),checks=[];
 const eq=(name,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({name,pass});if(!pass)throw Error(name);};
 const compact=s=>s.replace(/\s+/g," ").trim();
 for(const k of ["source","audit","foundation","double"]){const p=H.textPin(input[k]),q=input.expected[k];eq(k+" full exact pin",[p.bytes,p.sha256,p.git_blob],[q.bytes,q.sha256,q.git_blob]);}
 const sig=U.signature(input.source,input.expected.endpoint);
 eq("full7 names",sig.names,input.expected.arguments);
 eq("full physical type",compact(sig.source_type),compact(input.expected.type));
 const au=U.signature(input.audit.replace("example (e","theorem imported_audit (e"),"imported_audit");
 eq("full imported audit type",compact(au.source_type),compact(sig.source_type));
 eq("audit fully applied",input.audit.includes("e L he hRoom hcE hPrefix hGuard"),true);
 eq("two exact imports",input.source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Direct196Nongrowth.Double"]);
 eq("no hole or added axiom",/\b(?:sorry|admit|axiom|unsafe)\b/.test(input.source+"\n"+input.audit),false);
 eq("one public declaration",input.source.match(/^theorem /gm)?.length,1);
 eq("one new private lemma",input.source.match(/^private theorem /gm)?.length,1);
 for(const[n,t]of Object.entries(input.reuse.foundationAPIs))eq(n+" literal reused API",U.signature(input.foundation,n).source_type,t);
 eq("double_guard_nine exact reused API",U.signature(input.double,"double_guard_nine").source_type,input.reuse.doubleAPI);
 eq("guard elimination retains disjunction",input.source.includes("rcases hNine with hTwo | hOne"),true);
 eq("Q lower2 before Q reflected3",input.source.indexOf("have hQLow2 :")<input.source.indexOf("have hQBack3 :"),true);
 eq("reflected quotient orientations",input.source.includes("hEBack3raw.symm hQBack3raw.symm hEmit3"),true);
 return{schema:"root370-ng249-author-report-v1",status:"SOURCE_REVIEW_PASS_UNCOMPILED",checks,findings:input.findings,source:input.expected.source,audit:input.expected.audit,independent:input.independent,invocations:1,failedComparisons:0,sourceEdits:0,native:0,reproduction:"Run this exact checker once against the exact full AUTHOR_INPUT.json. No ancestor proof or finite classification replay."};
};