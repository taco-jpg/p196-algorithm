function independent283Repair(I){
 const H=(0,eval)(I.hashHelper+"\n({fingerprint})"),R=(0,eval)(I.reader+"\nmakeTypeReader()"),rows=[];
 const add=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),s=I.original.body,c=I.current.body,d=JSON.parse(I.delta.body),log=I.log.body;
 for(const [name,r] of Object.entries(I.origins))add("whole current origin "+name,r.whole_readback===true&&eq(H.fingerprint(r.body),r.pin));
 add("delta original pin",eq(d.original,H.fingerprint(s)));add("delta current pin",eq(d.current,H.fingerprint(c)));add("full audit pin",eq(d.full_literal_audit_unchanged,H.fingerprint(I.audit.body)));
 const declNames=x=>[...x.matchAll(/^(?:(?:private|protected)\s+)?(?:theorem|def|lemma)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]),oldNames=declNames(s),newNames=declNames(c);
 add("complete38 declaration inventory",eq(oldNames,newNames)&&oldNames.length===38);
 for(const name of oldNames){const a=R.declaration(s,name),b=R.declaration(c,name);add("complete unchanged header "+name,a.header===b.header);if(name!==I.publicName)add("whole unchanged declaration body "+name,a.body===b.body);}
 let forward=s,inverse=c,added=[];
 for(const g of d.groups){
   add("unique forward preimage "+g.name,forward.split(g.old).length-1===1);
   add("insertion retains old anchor "+g.name,g.new.startsWith(g.old));
   const tail=g.new.slice(g.old.length),commands=tail.trim().split("\n").filter(Boolean);
   add("only three local type changes "+g.name,commands.length===3&&commands.every(x=>/^\s*change .+ at [A-Za-z0-9_]+$/.test(x)));
   added.push(...commands);
   forward=forward.replace(g.old,g.new);
 }
 for(const g of [...d.groups].reverse()){add("unique inverse preimage "+g.name,inverse.split(g.new).length-1===1);inverse=inverse.replace(g.new,g.old);}
 add("whole forward equals current",forward===c);add("whole inverse equals original",inverse===s);
 const aliases={k:"j+1",l:"k+1",m:"l+1"};
 function expand(ast){if(!Array.isArray(ast))return ast;if(ast[0]==="id"&&aliases[ast[1]])return expand(R.parse(aliases[ast[1]]));return ast.map((v,i)=>i===0?v:expand(v));}
 const expected={
  uNineK:"U (j+1)=9",tNineK:"T (j+1)=9",rEighteenK:"R (j+1)=18",
  uThree:"U (k+1)=3",tForm:"T (k+1)=7+carry U (L-((k+1)+1))",rForm:"R (k+1)=14+2*carry U (L-((k+1)+1))+carry T (L-((k+1)+1))",
  uFour:"U (k+1)=4",tNine:"T (k+1)=9",rEighteen:"R (k+1)=18",
  uNineL:"U (k+1)=9",tNineL:"T (k+1)=9",rEighteenL:"R (k+1)=18",
  uNineM:"U (l+1)=9",tNineM:"T (l+1)=9",rEighteenM:"R (l+1)=18"
 };
 add("exact fifteen distinct alias commands",added.length===15&&new Set(added.map(x=>x.match(/ at (\w+)$/)[1])).size===15);
 for(const line of added){const m=line.match(/^\s*change (.+) at (\w+)$/);add("definitionally SAME local hypothesis "+m[2],Object.hasOwn(expected,m[2])&&eq(expand(R.parse(m[1])),expand(R.parse(expected[m[2]]))),{target:m[1],returned_type:expected[m[2]]});}
 const pb=R.declaration(s,I.publicName).body,pc=R.declaration(c,I.publicName).body;
 for(const line of ["let T := nextColumns U L","let R := nextColumns T L","let Q := nextColumns R L","let k := j+1","let l := k+1","let m := l+1"])add("same existing local definition "+line,pb.includes(line)&&pc.includes(line));
 add("nineAfterFive exact returned row",s.includes("Matched P W (i+1) 4 ∧ U (i+1)=9 ∧ T (i+1)=9 ∧ R (i+1)=18"));
 add("nextPorts exact lower returned row",s.includes("(U v=3 ∧ T v=7+a ∧ R v=14+2*a+b)"));
 add("same first local supplier call",d.groups[0].old.includes("nineAfterFive j matchedJ"));
 add("same rejected local supplier call",d.groups[4].old.includes("nineAfterFive l matchedL"));
 add("existing nextPorts call at k",pb.includes("have portsL := nextPorts k 4"));
 const err=[...log.matchAll(/^OneEightLow111BaseOneSixTwelveElevenSmallReturnCore\.lean:(\d+):(\d+): error:/gm)].map(m=>({line:+m[1],column:+m[2]}));
 const expectedLines=[490,493,496,502,535,537,547,578,581,584,601,604,607,613,619,622,629];
 add("all17 actual error headers",eq(err.map(x=>x.line),expectedLines)&&eq(err,d.actual_failure.error_headers));
 add("all17 sites covered once",eq(d.groups.flatMap(x=>x.actual_error_lines).sort((a,b)=>a-b),expectedLines));
 add("complete7009 rawlog authority",I.log.pin.bytes===7009&&I.log.pin.git_blob_sha1==="4a05fa0e3c69a84885d582b8a44c611206f0e35f");
 const queries=x=>x.split("\n").filter(l=>/^#/.test(l));
 add("source2 query inventory exact",eq(queries(s),queries(c))&&queries(c).length===2);
 add("full audit2 query inventory",queries(I.audit.body).length===2&&I.audit.pin.git_blob_sha1==="33af0fb6d21b163ac1539f1669a9799bd7388b37");
 add("public22 exact unchanged inputs",R.declaration(s,I.publicName).groups.length===22&&R.declaration(c,I.publicName).groups.length===22);
 add("no added proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(R.strip(c)));
 add("prefix imports options unchanged",s.slice(0,s.indexOf("private theorem"))===c.slice(0,c.indexOf("private theorem")));
 add("prior genuine authority exact",I.priorPeer.pin.git_blob_sha1==="9201835997cc5f9d0fb398f2eb94205ad9784bfb"&&eq(H.fingerprint(I.priorPeer.body),I.priorPeer.pin));
 return {schema:"P196_SOURCE283_REPAIR01_GENUINE_CURRENT_COMPARISONS_V1",rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),author_suite_executed:false,old_suite_executed:false};
}
function custody283Repair(I){
 const rows=[],add=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),o=I.origins,d=I.descriptor,m=I.authorMain,i=I.index,r=I.readback,c=I.carrier;
 add("descriptor all current pins",eq(d.source,I.current.pin)&&eq(d.full_audit,I.audit.pin)&&eq(d.main,I.authorMainPin)&&eq(d.delta,I.delta.pin)&&eq(d.carrier,I.carrierPin)&&eq(d.index,I.indexPin)&&eq(d.readback,I.readbackPin));
 add("author report and retained genuine authority",eq(m.source,d.source)&&eq(m.full_literal_audit,d.full_audit)&&eq(m.exact_delta,d.delta)&&m.retained_prior_authority.genuine_main===I.priorPeer.pin.git_blob_sha1);
 for(const e of i.files)add("index "+e.path,!!o[e.path]&&eq(e.pin,o[e.path].pin));
 for(const e of c.files)add("carrier "+e.path,!!o[e.path]&&eq(e.pin,o[e.path].pin)&&e.text===o[e.path].body);
 add("readback all nine origins",eq(r.files,i.files)&&i.files.length===9&&r.files.every(x=>x.whole_read));
 add("uncompiled current status",m.status==="SOURCE_ONLY_UNCOMPILED"&&d.native===0&&d.ref===0);
 return {rows,total:rows.length,passed:rows.filter(x=>x.pass).length};
}

