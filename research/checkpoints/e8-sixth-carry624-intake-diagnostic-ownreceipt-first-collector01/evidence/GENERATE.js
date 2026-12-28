function generateOwnreceipt(c,oldPublisher,oldWorkflow,G){
 const trace={publisher:[],workflow:[]};
 function change(s,oldText,newText,label,kind){
  if(oldText===newText)throw Error("unexpected no-op "+label);
  const starts=[];let p=0;
  while((p=s.indexOf(oldText,p))>=0){starts.push(p);p+=oldText.length;}
  if(!starts.length)throw Error("missing baseline literal "+label);
  let out="",last=0;const regions=[];
  for(const at of starts){out+=s.slice(last,at);regions.push({before_start_utf16:at,after_start_utf16:out.length,before:oldText,after:newText});out+=newText;last=at+oldText.length;}
  out+=s.slice(last);
  let inverse=out;for(const r of [...regions].reverse()){if(inverse.slice(r.after_start_utf16,r.after_start_utf16+r.after.length)!==r.after)throw Error("reverse region");inverse=inverse.slice(0,r.after_start_utf16)+r.before+inverse.slice(r.after_start_utf16+r.after.length);}
  if(inverse!==s)throw Error("whole inverse "+label);
  trace[kind].push({label,region_count:regions.length,before_pin:G.textPin(s),after_pin:G.textPin(out),regions,whole_reverse_exact:true});return out;
 }
 const pchange=(s,a,b,l)=>change(s,a,b,l,"publisher"),wchange=(s,a,b,l)=>change(s,a,b,l,"workflow");
 const oldSlug="e8-phase-nine-fifth-carry624-source01-first-collector01";
 let p=oldPublisher;
 p=pchange(p,'"""Preserve exact successful Phase-nine Fifth Carry624 SOURCE01 preparation artifacts as immutable Git objects only."""','"""Preserve the exact Sixth Carry624 diagnostic collector ownreceipt as immutable Git objects only."""',"opening description");
 p=pchange(p,oldSlug,c.slug,"collector branch/workflow/local receipt directory");
 p=pchange(p,"ORIGINAL_RUN = 52188121482","ORIGINAL_RUN = "+c.producer.run,"producer run");
 p=pchange(p,"ORIGINAL_JOB = 161381209438","ORIGINAL_JOB = "+c.producer.job,"producer job");
 p=pchange(p,'ORIGINAL_HEAD = "5678c3f2328262623695687b3ee293b80f12a274"','ORIGINAL_HEAD = "'+c.producer.commit+'"',"producer head");
 const oldExpected='EXPECTED = {\n    18007437282: (483, "9bdc5d5abfa41337584d38ed0203e52900bb530001be8dc43d69ea82708a5e19", "original_upload_receipt"),\n    18006169950: (7981072, "7a679bba3e5a34d845daa5555247929392f17e0bd900efad97853a51c97756eb", "original_output"),\n}';
 const a=c.selected_originals[0];
 p=pchange(p,oldExpected,'EXPECTED = {\n    '+a.id+': ('+a.bytes+', "'+a.sha256+'", "'+a.label+'"),\n}',"exact singleton selected artifact descriptor");
 p=pchange(p,'PREFIX = "reports/research/EightPhaseNineFifthCarry624Source01/52188121482"','PREFIX = "'+c.output_prefix+'"',"output prefix");
 p=pchange(p,"e8-phase-nine-fifth-carry624-source-prepare01",c.producer.branch.slice("research/".length),"producer branch/workflow identity");
 p=pchange(p,"for aid in (18007437282, 18006169950):","for aid in ("+a.id+",):","explicit singleton tuple");
 const pp=G.textPin(p);
 let w=oldWorkflow;
 w=wchange(w,"E8 immutable original successful Phase-nine Fifth Carry624 SOURCE01 publication","E8 immutable original Sixth diagnostic ownreceipt recovery","workflow description");
 w=wchange(w,oldSlug,c.slug,"collector workflow identities");
 w=wchange(w,"e8_phase_nine_fifth_carry624_source01_first_collector01_v1",c.control_root.slice("research/ci/".length),"publisher runtime path");
 w=wchange(w,"assert p.stat().st_size == 15240","assert p.stat().st_size == "+pp.bytes,"publisher byte guard");
 w=wchange(w,"2844011fc9bac33840a8225d041220cd0b9a08ab0becb2f0ed6ee6ac907da1e0",pp.sha256,"publisher digest guard");
 return{publisher:p,workflow:w,trace};
}
