function checkSource(I,parse,H){
 const checks=[];const c=(name,pass)=>checks.push({name,pass:!!pass});
 const ds=parse.declarations(I.source),pub=ds.filter(d=>!d.private&&d.kind==="theorem");
 c("one exact public endpoint",pub.length===1&&pub[0].name==="actual196_ten_eight_four_impossible");
 c("seven exact callers",JSON.stringify(parse.explicitArguments(pub[0].raw_type))===JSON.stringify(["k","W","d","hcanon","h0","h1","h2"]));
 const au=parse.auditExamples(I.audit);
 c("complete imported type literal equality",au.length===1&&au[0].raw_type===pub[0].raw_type);
 c("public actual canonical statement",pub[0].raw_type.includes("Canonical (orbit 196 k) d W"));
 c("exact 104 premises",["columnSum d W 0 = 10","columnSum d W 1 = 8","columnSum d W 2 = 4"].every(s=>pub[0].raw_type.includes(s)));
 c("conclusion False",pub[0].raw_type.trim().endsWith(": False"));
 c("no supplied clock or width premise",!pub[0].raw_type.includes("≤")&&!pub[0].raw_type.includes("0 <"));
 c("no prohibited proof admission or native decision",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(I.source));
 c("no finite lookup invocation",!/\b(lookupC|wordCode|FwdW3|late_prefix_mem)\b/.test(I.source));
 const donor=parse.declarations(I.inputs.tenEightTemplate.content);
 for(const name of I.reused_names){const a=donor.find(d=>d.name===name),b=ds.find(d=>d.name===name);c("literal existing private block "+name,!!a&&!!b&&a.whole===b.whole);}
 c("reuse of accepted FiveSmall public cover",I.source.includes("Direct196Nongrowth.FiveSmallIncoming.five_small_incoming_cover"));
 c("reuse of accepted TwoTenTwelve public cover",I.source.includes("Direct196Nongrowth.TwoTenTwelveIncoming.two_ten_twelve_incoming_cover"));
 c("reuse of public actual predecessor",I.source.includes("Direct196Overflow.ZeroGapASecondActual.previous_columns k W d hk hc"));
 c("numeric width guard retained",I.source.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&I.source.includes("have hk3 : 3 ≤ k"));
 c("both subtraction identities explicit",I.source.includes("(k-1)-1 = k-2")&&I.source.includes("(k-2)-1 = k-3"));
 c("all three widths identified with SAME W",["L = W","M = W","N = W"].every(s=>I.source.includes(s)));
 c("terminal SAME row supplied to Global",I.source.includes("(k-3) u W hu hu0"));
 c("positive-second Global inequality used",I.source.includes("(htail.2.2.2 hpositive).1")&&I.source.includes("rw [hu1,hu2] at hbound"));
 for(const [name,item]of Object.entries(I.inputs)){const p=H(item.content);c("complete input pin "+name,p.bytes===item.bytes&&p.git_blob===item.git_blob&&p.sha256===item.sha256);}
 return {schema:"p196-r95-ten-eight-four-author-source-checks-v1",status:"SOURCE_COMPLETE_NATIVE_PENDING",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source:H(I.source),audit:H(I.audit),native_compiled:false,original196_status:"UNDECIDED"};
}