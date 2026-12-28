(function independentMathematics(input,pinText){
 const checks=[];function test(id,ok){checks.push({id,pass:!!ok});if(!ok)throw Error(id);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),docs=Object.fromEntries(input.documents.map(x=>[x.role,x])),api=JSON.parse(docs.api.text),source=docs.source.text,finite=JSON.parse(docs.finite_output.text),frozen=JSON.parse(docs.finite_input.text);
 const own=Object.fromEntries(api.own_declarations.map(x=>[x.name,x])),supplier=Object.fromEntries(api.supplier_declarations.map(x=>[x.role+"."+x.name,x]));
 function has(name,parts){const b=own[name]?.text;test("source-attachment/"+name,typeof b==="string"&&parts.every(s=>b.includes(s)));}
 test("frozen-actual-source",eq(frozen.lean.pin,pinText(source))&&frozen.lean.text===source);
 for(const f of frozen.source_files)test("finite-accepted-body/"+f.role,input.documents.some(d=>d.pin.git_blob===f.pin.git_blob&&d.text===f.text&&eq(pinText(f.text),f.pin)));
 const frameText=docs.supplier_Frames.text,block=frameText.match(/def frames : List Frame := \[([\s\S]*?)\n\]/);
 test("literal-physical-frame-table",!!block);
 const frameLines=block[1].split("\n").filter(s=>/^\s*\{ lowIn/.test(s)),frames=frameLines.map(l=>Object.fromEntries([...l.matchAll(/(\w+)\s*:=\s*(\[[^\]]*\]|\d+|true|false)/g)].map(m=>[m[1],JSON.parse(m[2])])));
 test("76-complete-frames",frames.length===76&&frames.every(f=>Array.isArray(f.targetLeft)&&f.highIn<=1));
 const rotation=docs.supplier_Rotation.text,frontier=docs.supplier_Frontier.text;
 const E=JSON.parse(frontier.match(/def eightEven : List Nat := (\[[^\]]*\])/)[1]),O=JSON.parse(frontier.match(/def eightOdd : List Nat := (\[[^\]]*\])/)[1]);
 const low=rotation.match(/def lowIn[\s\S]*?then (\[[^\]]*\]) else (\[[^\]]*\])/),LE=JSON.parse(low[1]),LO=JSON.parse(low[2]);
 test("literal-word-and-inlet-domains",eq(E,[0,16,5,8,3,11,14,9])&&eq(O,[10,7,12,13,11,5,7,4])&&LE.length===8&&LO.length===8);
 test("literal-phase-shift",supplier["Rotation.phase"].text.includes("t%304")&&supplier["Rotation.shift"].text.includes("(10*phase t/76)%8"));
 test("right-frame-preserves-crop-length",supplier["PeriodicCore.rightFrame"].text.includes("targetLeft := List.replicate f.targetLeft.length vPrev")&&supplier["Rotation.rightFrameAt"].text.includes("tableFrame (t%76)"));
 test("word-append-and-getD",supplier["LocalColumns.fullRow"].text.includes("word u++periodicRow (304*k) R u")&&supplier["LocalColumns.cell"].text.includes("Q.getD j 0"));
 test("scan-definitions",supplier["LocalColumns.lowAt"].text.includes("exitCarry (Q.take j) li")&&supplier["LocalColumns.highAt"].text.includes("exitCarry (Q.drop j).reverse hi"));
 test("accepted-width-all-phases",supplier["LEFT.full_length"].text.includes("(fullRow k R u).length=8+(R 0).length"));
 test("positive-return-periodization",supplier["PrefixReturn.periodic_edge"].text.includes("(hk : 0<k)")&&supplier["PrefixReturn.periodic_edge"].text.includes("ReturningRightCaps (304*k) R")&&supplier["PrefixReturn.periodic_edge"].text.includes("Accept (rightFrameAt t)"));
 const interior=supplier["LocalColumns.right_cap_interior_step"].header;
 test("exact-interior-boundary-preconditions",["(hpos : 0<j)","(hsource : j<Q.length)","targetLeft.length<=j","targetLeft.length<Z.length"].every(x=>interior.includes(x)));
 test("even-predecessor-and-odd-successor",supplier["LocalColumns.right_cap_interior_step"].text.includes("(cell Q (j-1)+highAt Q (rightFrameAt u).highIn j)%10")&&supplier["LocalColumns.right_cap_interior_step"].text.includes("(cell Q j+highAt Q (rightFrameAt u).highIn (j+1))%10"));
 const word=u=>{const p=u%304,s=Math.floor(10*p/76)%8,w=p%2?O:E;return w.slice(s).concat(w.slice(0,s));};
 const inlet=u=>(u%2?LO:LE)[Math.floor(10*(u%304)/76)%8];
 const lowPrefix=(u,j)=>word(u).slice(0,j).reduce((c,v)=>Math.floor((v+c)/10),inlet(u));
 const crops=[15,22,30,37];
 for(let u=8;u<=37;u++){
  test("actual-crop-length/"+u,frames[u].targetLeft.length===(crops.includes(u)?1:0));
  let expectedLow=u<=15?u%2:u<=22?1-u%2:u<=30?u%2:u%2;
  test("actual-low8/"+u,lowPrefix(u,8)===expectedLow);
  const expectedBulk=u<=15?(u%2?10:0):u<=22?(u%2?7:16):u<=30?(u%2?12:5):(u%2?13:8);
  test("actual-bulk7/"+u,word(u)[7]===expectedBulk);
 }
 test("crop15-fixed-anchors",word(16)[6]===0&&word(16)[7]===16&&lowPrefix(15,7)===0&&lowPrefix(15,8)===1);
 test("crop22-fixed-anchor",word(23)[7]===12&&lowPrefix(22,8)===1&&word(22)[7]===16);
 test("crop30-fixed-anchor",word(31)[7]===13&&lowPrefix(30,8)===0&&word(30)[7]===5);
 test("crop37-fixed-anchor",word(38)[7]===3&&lowPrefix(37,8)===1);
 for(let u=8;u<=37;u++)for(let j=7;j<=11;j++)test("width4-actual-index/"+u+"/"+j,j>0&&j<12&&frames[u].targetLeft.length<=j&&j-frames[u].targetLeft.length<12);
 test("terminal12-only-scan-cut",own.actual_high_recurrence.header.includes("(hj1 : j≤11)")&&own.actual_low_recurrence.header.includes("(hj1 : j≤11)")&&own.actual_high_bit.header.includes("(u j : Nat)")&&!source.includes("actual_cropped_step k R hk h hw 15 (Or.inl rfl)\n    12"));
 has("coefficient",["cell (fullRow k R u) j"]);
 has("lowScan",["lowAt (fullRow k R u) (rightFrameAt u).lowIn j"]);
 has("highScan",["highAt (fullRow k R u) (rightFrameAt u).highIn j"]);
 has("actual_high_bit",["existingSeamHeadHighBound","existingSeamHeadEdge k R hk h u","existingSeamHeadFrameHigh"]);
 for(const name of ["actual_uncropped_step","actual_cropped_step","actual_later_uncropped_step","actual_later_cropped_step"]){
  has(name,["(hk : 0<k)","ReturningRightCaps (304*k) R","4≤(R 0).length","7≤j","j≤11","right_cap_interior_step u j","existingSeamHeadEdge k R hk h u","existingSeamHeadLength k R hk h"]);
 }
 has("actual_fifteen_step",["highScan k R 15 12","cropThree","tripleOf","actual_cropped_step"]);
 has("actual_twenty_two_step",["highScan k R 22 11","cropPairTwentyTwo","actual_cropped_step","Prod.ext"]);
 has("actual_thirty_step",["highScan k R 30 10","cropSingleThirty","actual_later_cropped_step","pair_high_chain"]);
 has("actual_early_frontier",["induction fuel generalizing u","u+fuel=15","highScan k R 15 12","actual_fifteen_guard","actual_fifteen_step","choose_actual","apply ih (u+1)"]);
 has("actual_middle_frontier",["induction fuel generalizing u","u+fuel=22","highScan k R 22 11","actual_twenty_two_guard","actual_twenty_two_step","choose_actual","apply ih (u+1)"]);
 has("actual_pair_frontier",["induction fuel generalizing u","u+fuel=30","highScan k R 30 10","actual_thirty_guard","actual_thirty_step","choose_actual","apply ih (u+1)"]);
 has("choose_actual",["(ht : t≤1)","t=0 ∨ t=1","(hg : G t=true)","Bool.and_eq_true.mp hall"]);
 has("actual_last_pair",["u=31 ∨ u=33 ∨ u=35","highScan k R u 9","highScan k R (u+1) 9","actual_high_recurrence","odd_bound_certificate X T hx0 carry.symm","even_bound_certificate Y S"]);
 has("actual_last_crop_impossible",["actual_later_cropped_step k R hk h hw 37","coefficient k R 38 7=3","highScan k R 37 9","crop_thirty_seven_certificate X T hx0 edge.symm"]);
 has("actual_exact_seed_impossible",["actual_early_frontier k R hk h hw 7 8","actual_middle_frontier k R hk h hw 6 16","actual_pair_frontier k R hk h hw 7 23","actual_last_pair k R hk h hw 31","actual_last_pair k R hk h hw 33","actual_last_pair k R hk h hw 35","actual_last_crop_impossible k R hk h hw"]);
 const B=finite.block_checks;
 const table=(name,n)=>{const m=source.match(new RegExp("private def "+name+" : List (?:Triple|Pair) :=\\s*\\[([\\s\\S]*?)\\]"));return[...m[1].matchAll(/\((\d+(?:,\d+)+)\)/g)].map(x=>x[1].split(",").map(Number));};
 test("literal-triple-frontier",eq(table("tripleFrontier",3),B.triples)&&B.triples.length===28);
 test("literal-pair-frontier",eq(table("pairFrontier",2),B.pairs)&&B.pairs.length===31);
 test("two-selected-prefixes",eq(B.seeds,[[14,4,9,10],[3,13,9,14]])&&eq(frozen.block.seeds,B.seeds));
 test("saved-finite-scope",finite.status==="PASS_COMPUTATIONAL_ONLY_UNCOMPILED"&&finite.failed===0&&finite.old_full_seed_tables_repeated===false&&!finite.compiler_executed&&!finite.opaque_or_original_reads&&B.new_full_seed_enumeration===false&&B.calls.length===1792);
 const nodeKey=c=>[c.block,c.n,c.u,c.q.join(",")].join("/"),nodes=new Map();
 for(const c of B.calls){const key=nodeKey(c);if(!nodes.has(key))nodes.set(key,[]);nodes.get(key).push(c);}
 const member=(q,rows)=>rows.some(x=>eq(x,q));
 let transitions=0;
 for(const c of B.calls){
  const l=c.block==="middle"?1-c.u%2:c.u%2,bulk=c.block==="early"?0:c.block==="middle"?16:5,end=c.block==="early"?15:c.block==="middle"?22:30,len=c.block==="early"?4:c.block==="middle"?3:2;
  const high=Array(len+1).fill(0),low=Array(len+1).fill(0);high[len]=c.t;low[0]=l;
  for(let j=len-1;j>=0;j--)high[j]=Math.floor((c.q[j]+high[j+1])/10);
  for(let j=0;j<len;j++)low[j+1]=Math.floor((c.q[j]+low[j])/10);
  const z=c.q.map((v,j)=>(v+low[j])%10+(c.u%2?(v+high[j+1])%10:((j?c.q[j-1]:bulk)+high[j])%10));
  const guard=c.n?c.u%2===0||high[0]===(c.block==="early"?0:1):c.block==="early"?high[0]===0&&(c.q[0]+1)%10+(c.q[0]+high[1])%10===16:c.block==="middle"?(c.q[0]+1)%10+(16+high[0])%10===12:c.q[0]%10+(5+high[0])%10===13;
  test("saved-branch-equation/"+transitions,c.q.length===len&&c.q.every(x=>Number.isInteger(x)&&x>=0)&&[0,1].includes(c.t)&&c.n>=0&&c.n+c.u===end&&eq(z,c.next)&&guard===c.guard&&c.holds===true);
  if(guard){if(c.n>0)test("saved-branch-child/"+transitions,nodes.has(nodeKey({block:c.block,n:c.n-1,u:c.u+1,q:z})));
   else test("saved-crop-frontier/"+transitions,c.block==="early"?member(z.slice(1),B.triples):c.block==="middle"?member(z.slice(1),B.pairs):z[1]>=8&&z[1]<=10);}
  transitions++;
 }
 for(const[k,rows]of nodes)test("binary-guard-coverage/"+k,rows.length===2&&eq(rows.map(x=>x.t).sort(),[0,1]));
 for(const seed of B.seeds)test("selected-proof-root/"+seed.join(","),nodes.has(nodeKey({block:"early",n:7,u:8,q:seed})));
 for(const q of B.triples)test("middle-proof-root/"+q.join(","),nodes.has(nodeKey({block:"middle",n:6,u:16,q})));
 for(const q of B.pairs)test("pair-proof-root/"+q.join(","),nodes.has(nodeKey({block:"pair",n:7,u:23,q})));
 test("ordinary-decide-certificates",["early_fourteen_certificate","early_three_certificate","middle_certificate","pair_certificate","odd_bound_certificate","even_bound_certificate","crop_thirty_seven_certificate"].every(n=>own[n].text.endsWith("by decide")));
 const seenScalar=new Set();
 for(const r of B.scalar){const isX=Object.hasOwn(r,"x"),v=isX?r.x:r.y,key=(isX?"x":"y")+v+":"+r.t,z=isX?(v+1)%10+(v+r.t)%10:v%10+(8+Math.floor((v+r.t)/10))%10;
  test("saved-last-scalar/"+key,!seenScalar.has(key)&&Number.isInteger(v)&&v>=0&&v<=(isX?10:2)&&[0,1].includes(r.t)&&r.z===z&&(isX?(v<8||Math.floor((v+r.t)/10)!==1||z<=2)&&(v<8||z!==3):z>=8&&z<=10));seenScalar.add(key);
 }
 test("complete-last-scalar-domains",seenScalar.size===28);
 test("nine-corner-retained",B.scalar.some(r=>r.x===9&&r.t===0&&r.z===9)&&B.scalar.some(r=>r.x===9&&r.t===1&&r.z===0));
 for(const s of finite.selected){test("saved-prefix-layer-boundaries/"+s.seed.join(","),s.layers.length===31&&eq(s.layers[0].rows,[s.seed])&&s.layers[0].phase===8&&s.layers.at(-1).phase===38&&s.layers.at(-1).rows.length===0&&eq(s.layers.find(x=>x.phase===31).rows,[[8],[9],[10]])&&eq(s.layers.find(x=>x.phase===23).rows,B.pairs));}
 test("no-phase7-or-fourth18-premise",api.public_definitions.every(d=>!/(?:lowAt|highAt|phase_seven|=18|∃)/.test(d.type)));
 return {schema:"p196.e8.crop37.independent-mathematics-checks.v1",status:"PASS_ACTUAL_ROW_ATTACHMENTS_AND_SAVED_CERTIFICATE_UNCOMPILED",check_count:checks.length,failed:0,checks,saved_branch_records_checked:transitions,saved_certificate_nodes:nodes.size,saved_scalar_records:B.scalar.length,actual_frame_range:[8,37],minimum_cap_width:4,crops:[15,22,30,37],source:api.source,old_1710_1691_census_repeated:false,new_state_enumeration:false,author_finite_evaluator_executed:false,compiler_executed:false,qualification:"Saved finite certificate records were checked pointwise with recursive-child coverage. No new search, cap census, realizability inference or Lean acceptance is asserted."};
})
