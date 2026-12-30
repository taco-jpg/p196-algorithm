function verifySource272HelperNewlines(input) {
 function body(s,name){const token="private theorem "+name,start=s.indexOf(token);if(start<0)throw Error("Missing helper "+name);const next=/\n(?:private theorem|def|theorem) /.exec(s.slice(start+1));if(!next)throw Error("Missing helper end "+name);return s.slice(start,start+1+next.index).trimEnd()+"\n";}
 const rows=[];
 for(const [helper,copy] of Object.entries(input.helperCopies)){
  rows.push({id:"helper.current."+helper,pass:body(input.source,helper)===copy,detail:"Complete declaration through its terminal newline equals the exact copied body."});
  const donor=helper==="low010_high101_scalar"?input.source223:input.parent;
  rows.push({id:"helper.origin."+helper,pass:body(donor,helper)===copy,detail:"Complete donor declaration through its terminal newline equals the exact copied body; zero new credit."});
 }
 return{comparisons:rows.length,all_pass:rows.every(x=>x.pass),rows,candidate_changed:false};
}