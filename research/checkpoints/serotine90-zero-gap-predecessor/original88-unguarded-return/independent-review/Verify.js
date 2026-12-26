function reviewOriginal18UnguardedComposition(input){
 const U=Function(input.utility_factory)(),checks=[];
 const ck=(name,ok,detail)=>checks.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});
 const files=Object.fromEntries(input.author_input.files.map(f=>[f.role,f]));
 const bodies=input.author_input.sources,source=files.source.content,audit=files.audit.content;
 function strip(s){let o="",depth=0;for(let i=0;i<s.length;i++){if(s.slice(i,i+2)==="/-"){depth++;i++;continue;}if(depth&&s.slice(i,i+2)==="-/"){depth--;i++;continue;}if(depth){if(s[i]==="\n")o+="\n";continue;}if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;o+="\n";continue;}o+=s[i];}if(depth)throw Error("Unclosed block comment");return o;}
 const norm=s=>strip(s).replace(/\s+/g,"");
 function unparen(s){s=s.trim();for(;;){if(s[0]!=="("||s[s.length-1]!==")")return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}}
 function decl(body,name,example=false){const s=strip(body),pattern=example?/^example\b/m:new RegExp("^theorem "+name+"\\b","m"),m=pattern.exec(s);if(!m)throw Error("Missing declaration "+name);let at=m.index+m[0].length,groups=[],args=[];while(/\s/.test(s[at]||""))at++;while(s[at]==="("||s[at]==="{"){const start=at,open=s[at],close=open==="("?")":"}";let d=0;do{if(s[at]===open)d++;if(s[at]===close)d--;at++;}while(d&&at<s.length);const g=s.slice(start,at),colon=g.indexOf(":");if(colon<0)throw Error("Untyped binder");groups.push(g);args.push(...g.slice(1,colon).trim().split(/\s+/));while(/\s/.test(s[at]||""))at++;}if(s[at]!==":")throw Error("Missing result colon");const startResult=at+1,tail=s.slice(startResult),bm=/\s*:=\s*by\b/.exec(tail);if(!bm)throw Error("Missing proof");return{args,groups,result:tail.slice(0,bm.index).trim(),proof:tail.slice(bm.index+bm[0].length).split(/^#print/m)[0].trim()};}
 function parts(s){s=unparen(s);if(s.startsWith("∃")||s.startsWith("∀"))return[s];let d=0,b=0,c=0,last=0,out=[];for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(s[i]==="[")b++;if(s[i]==="]")b--;if(s[i]==="{")c++;if(s[i]==="}")c--;if(!d&&!b&&!c&&s[i]==="→")break;if(!d&&!b&&!c&&s[i]==="∧"){out.push(s.slice(last,i).trim());last=i+1;}}out.push(s.slice(last).trim());return out;}
 const eq=(a,b)=>norm(unparen(a))===norm(unparen(b));
 const main=decl(source,"original88_retained_profile_first_bit_zero"),auditD=decl(audit,"",true);
 const parentName="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedNextCellFifteen",ageName="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate",firstName="P196Research82.Source35RetainedA17FirstBitZero";
 const parent=decl(bodies[parentName],"original88_retained_donor_next_cell_fifteen_of_first_bit_zero"),age=decl(bodies[ageName],"original88_retained_head_four_forces_late_time"),first=decl(bodies[firstName],"same_retained_source35_first_bit_zero");
 const expectedArgs=["t","K","e13","f13","u17c","v17c","w17c","H17c","x13","p14c","q15c","r16c","a17c","hK","hRows","he","hPrefix","hwOne"];
 ck("exact18 original caller names",JSON.stringify(main.args)===JSON.stringify(expectedArgs));
 ck("parent caller binder groups literal",norm(main.groups.join(""))===norm(parent.groups.join("")));
 ck("age caller binder groups literal",norm(main.groups.join(""))===norm(age.groups.join("")));
 ck("full18 imported caller groups literal",norm(main.groups.join(""))===norm(auditD.groups.join("")));
 ck("full imported result literal",eq(main.result,auditD.result));
 const blocks=parts(main.result),pf=parts(parent.result),af=parts(age.result);
 ck("four outer result blocks",blocks.length===4,blocks.length);
 ck("all15 prior fields preserved",pf.length===15&&eq(blocks[0],parent.result),pf.length);
 ck("all10 age fields preserved",af.length===10&&eq(blocks[1],age.result),af.length);
 const sub={L:"((K-1)-1)",q:"x13",z:"p14c",dy:"q15c",dx:"r16c",r:"a17c",u:"u17c",v:"v17c",w:"w17c",H:"H17c"};
 const instantiated=first.result.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>sub[x]||x);
 ck("exact full13 supplier result on same original tuple",eq(blocks[2],instantiated));
 const guard=unparen(pf[14]),arrow=guard.indexOf("→");
 ck("prior selected guard is exactly u17c=0",norm(guard.slice(0,arrow))==="u17c=0");
 ck("complete guarded return becomes exact fourth block",eq(blocks[3],guard.slice(arrow+1)));
 ck("age final projection is110<=t",norm(af[9])==="110≤t");
 ck("first supplier right projection is u=0",norm(parts(first.result)[1])==="u=0");
 const args=expectedArgs.join(" "),p=norm(main.proof);
 ck("same original parent application",p.includes(norm("ZeroGapOriginal88SelectedNextCellFifteen.original88_retained_donor_next_cell_fifteen_of_first_bit_zero "+args)));
 ck("same original age application",p.includes(norm("ZeroGapOriginal88PrefixAgeCertificate.original88_retained_head_four_forces_late_time "+args)));
 ck("exact ninth right projection supplies late110",p.includes(norm("have hLate : 110 ≤ t := hAge"+".2".repeat(9))));
 ck("literal13 supplier application",p.includes(norm("P196Research82.Source35RetainedA17FirstBitZero.same_retained_source35_first_bit_zero t ((K-1)-1) x13 p14c q15c r16c a17c u17c v17c w17c H17c hLate hRows")));
 ck("same prior fourteenth right projection consumes same proved first bit",p.includes(norm("have hSelected := (hPrior"+".2".repeat(14)+") hFirst.2")));
 ck("four constructed blocks use identical proof objects",p.endsWith(norm("exact ⟨hPrior, hAge, hFirst, hSelected⟩")));
 ck("no placeholder/custom axiom/native evaluator in new source",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(strip(source)));
 ck("no misplaced declaration doc comment in audit",!audit.includes("/--"));
 const closure=JSON.parse(files.closure.content),seen=new Set(),order=new Map(closure.topological_modules.map((m,i)=>[m,i]));let edges=0;
 ck("full closure33 nodes",closure.rows.length===33&&Object.keys(bodies).length===33);
 for(const row of closure.rows){const body=bodies[row.module],id=U.rawIdentity(U.utf8Encode(body));ck("exact source identity "+row.module,id.bytes===row.bytes&&id.sha256===row.sha256&&id.computed_git_blob===row.computed_git_blob);ck("unique source node "+row.module,!seen.has(row.module));seen.add(row.module);const imports=strip(body).split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());ck("literal complete import list "+row.module,JSON.stringify(imports)===JSON.stringify(row.imports));for(const dep of imports){if(dep==="Std"||dep==="Init")continue;edges++;ck("dependency precedes consumer "+row.module+"<-"+dep,order.has(dep)&&order.get(dep)<order.get(row.module));}}
 ck("exact48 project import edges",edges===48,edges);
 const common=closure.rows.filter(x=>x.module==="P196Research82.Source35OriginalRowIdentification");
 ck("single selected shared row-definition node",common.length===1&&common[0].computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492");
 ck("selected parent source unchanged",U.rawIdentity(U.utf8Encode(bodies[parentName])).computed_git_blob==="101928abb47a6613283d3faf110e5f326fccdaeb");
 ck("selected age source is corrected cda853",U.rawIdentity(U.utf8Encode(bodies[ageName])).computed_git_blob==="cda85373a961e58e93dca6d3280027665973a498");
 ck("selected first-bit supplier unchanged",U.rawIdentity(U.utf8Encode(bodies[firstName])).computed_git_blob==="3469ce5f871b11fa67293565a866099a2adf2f56");
 ck("author334 reproduced exactly once",input.author_reproduced_once===true&&input.author_result.count===334&&input.author_result.failed===0);
 const failed=checks.filter(x=>!x.passed);
 return{schema:"p196-root-independent-original18-unguarded-composition-review-v1",status:failed.length?"FAIL_SOURCE_REVIEW":"PASS_SOURCE_REVIEW_ONLY",count:checks.length,failed:failed.length,failures:failed,checks,scope:{arguments:18,outer_blocks:4,prior_fields:15,age_fields:10,nodes:33,edges:48},native_executed:false,qualification:"Independent literal type, original tuple, projection, graph and source checks. No Lean or kernel acceptance."};
}