function checkSource(i,parse){
const s=i.source,a=i.audit,ds=parse(s),out=[];
const add=(name,pass)=>out.push({name,pass:!!pass});
add("26 declarations, one public",ds.length===26&&ds.filter(x=>!x.private).length===1);
add("12 exact donated declarations",i.donors.length===12&&i.donors.every(d=>ds.find(x=>x.name===d.name)?.raw===d.full_declaration));
add("raw full public type exact",ds.find(x=>x.name===i.endpoint).header==="theorem "+i.endpoint+i.raw_type);
add("literal audit exact",a.slice(a.indexOf("example")+7,a.indexOf(":=",a.indexOf("example")))===i.raw_type);
add("complete eleven caller application",a.includes("k W u d hk hcanon hW hu h0 h1 h2"));
add("source print inside namespace",s.indexOf("#print axioms")<s.indexOf("end "+i.module));
add("Foundation-only direct import",s.match(/^import .+$/gm)?.join("\n")==="import P196.Foundations.LychrelDigitSums");
add("five explicit width equality selections",(s.match(/subst h[LNPQR]W/g)||[]).length===5);
add("no placeholders or native tactics",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx/.test(s));
return {checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out};}
