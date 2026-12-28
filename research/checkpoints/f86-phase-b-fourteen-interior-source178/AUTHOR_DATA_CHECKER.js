
function decls(s) {
 const matches=[...s.matchAll(/^(?:(private) )?(theorem|def) ([^\s(:]+)[\s\S]*?:=/gm)];
 return matches.map((m,i)=>{
   const start=m.index,header=m[0].slice(0,-2).trimEnd(),tail=s.slice(start+m[0].length);
   const endRel=tail.search(/\n(?:(?:private )?(?:theorem|def) |#print|end )/);
   const end=endRel<0?s.length:start+m[0].length+endRel;
   return {name:m[3],kind:m[2],private:!!m[1],header,body:s.slice(start+m[0].length,end).trimEnd(),block:s.slice(start,end).trimEnd()};
 });
}
function telescope(header) {
 const first=header.search(/\b(?:theorem|def) [^\s(:]+/);
 let s=header.slice(first).replace(/^(?:theorem|def) [^\s(:]+/,""),i=0,args=[],groups=[];
 while(i<s.length){
  while(/\s/.test(s[i]||""))i++;
  if(!"([{".includes(s[i]||"\0"))break;
  const start=i,stack=[s[i++]];while(i<s.length&&stack.length){let ch=s[i++];if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch))stack.pop();}
  const group=s.slice(start,i),inner=group.slice(1,-1),colon=inner.indexOf(":");
  if(colon<0)throw Error("binder colon");
  const names=inner.slice(0,colon).trim().split(/\s+/);args.push(...names);groups.push(group);
 }
 while(/\s/.test(s[i]||""))i++;
 if(s[i]!==":")throw Error("result colon");
 return {args,groups,telescope:s.slice(0,i),result:s.slice(i+1).trim()};
}
function balanced(s){const stack=[];for(const ch of s){if("([{".includes(ch))stack.push(ch);else if(")]}".includes(ch)){const p=stack.pop();if(!p||"([{".indexOf(p)!==")]}".indexOf(ch))return false;}}return stack.length===0;}
function compact(s){return s.replace(/\s+/g," ").trim();}

function strip(s){s=s.trim();for(;;){if(s[0]!=="(")return s;let depth=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;if(depth===0){end=i;break;}}if(end!==s.length-1)return s;s=s.slice(1,-1).trim();}}
function split(s){s=strip(s);let depth=0;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")")depth--;else if(s[i]==="∧"&&depth===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("no top conjunction");}
function leadingGuardsExact(s,n){let depth=0,count=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(s[i]==="→"&&depth===0){count++;if(count===n)return{prefix:s.slice(0,i+1),body:s.slice(i+1).trim()};}}throw Error("Missing guards");}
function verifyPhaseBFourteenInterior(files,H){
 const expected={"draft/EightSeventeenFourteenInterior.lean":{"bytes":29420,"sha256":"1a87cabe5459cc3631ca156b6a93fb1574c7c1916b2c32be112387a09fefce7e","git_blob_sha1":"399332a853d5cd5067579631a9ee24bdb57b07a6","mode":"100644"},"draft/SeventeenOneU26OneFourteenInterior.lean":{"bytes":46292,"sha256":"59ea3a9cec1d77111a448020fca747b1d64776d6ac4f0830e751d861a522a7c6","git_blob_sha1":"6ca27fc38790bac0697df31144d8595a208db554","mode":"100644"},"draft/EightSeventeenFourteenInteriorAudit.lean":{"bytes":40197,"sha256":"4e3ffc78d3973821cfa0ccbcd9a33604895c355f58402a246b0b0147659bed05","git_blob_sha1":"6253f3ac9022a865670ecd745dd1d63c064856da","mode":"100644"},"draft/SeventeenOneU26OneFourteenInteriorAudit.lean":{"bytes":59012,"sha256":"4c83712665ab11c3b9878b1d35c79aebadd63f3cf162380a58e545e63b13045a","git_blob_sha1":"ccf9bd09666d9c3421abfa5f2838a8554bb7840e","mode":"100644"},"reference/Parent/EightSeventeenFourteenMatchedReturn.lean":{"bytes":39913,"sha256":"5b5a76f48507505550b947f51493e7c20881dc2eff031af4aa6b017b7752549f","git_blob_sha1":"d762dcffba287132029e0d6b8f882fa56b16d11b","mode":"100644"},"reference/Parent/SeventeenOneU26OneFourteenMatchedReturn.lean":{"bytes":39144,"sha256":"b4e6c4c820acc17ebe2cfa11fcbd3c5e2ee79c76a863a162ec3f4f0d8b8e8fe5","git_blob_sha1":"e32e889e4cc31cbbc9ff911ba64d175f0176714e","mode":"100644"},"reference/Parent/EightSeventeenFourteenMatchedReturnAudit.lean":{"bytes":35518,"sha256":"d6790154971120acb27e9b05145c885c7d880a53d77441d8fb52269855b4541c","git_blob_sha1":"cca64b46928e6ed62b7073401b55e57a6f2239ef","mode":"100644"},"reference/Parent/SeventeenOneU26OneFourteenMatchedReturnAudit.lean":{"bytes":47385,"sha256":"e3141be6e476966a30f21f89e51729bc06a056f4dce1dcc52fe8a27c83be1a69","git_blob_sha1":"82ff1953e42a582518b4be487f3425c716779880","mode":"100644"},"reference/Parent/SOURCE_SCOPE.json":{"bytes":1682,"sha256":"fa13819a3611f554c2ed6bfbc1a73a31c0baad4c40afd997b89a7f2174662732","git_blob_sha1":"6b5a78c4c942bb1d3fb04847764cba7c4d32cc9e","mode":"100644"},"reference/Parent/SOURCE_COMPOSITION.json":{"bytes":135847,"sha256":"8a2805aa4563c9fd2f2315fa5b2c7b790389e8a214b3df6e28115bef6ffa3063","git_blob_sha1":"cbb81f6f2e53a249f63af2af342764106c2e80f3","mode":"100644"},"reference/Parent/SOURCE_READBACK.json":{"bytes":233168,"sha256":"571e259a958d66addc2d56af3916fccde60e46936faa45f778f891fd215b02fd","git_blob_sha1":"da402731e9ceed69efcfe139b70397450232a0be","mode":"100644"},"reference/Parent/PUBLICATION_COMPLETE.json":{"bytes":3174,"sha256":"dc0d0530db3152dc661a502eaf9cf799d9e5819d1a4dc218ea3e7307d50c7749","git_blob_sha1":"649437ebe7413826dd8212d7ff736985f62e0c97","mode":"100644"},"reference/Checked/ROW_HELPER_SOURCE.lean":{"bytes":10832,"sha256":"de805e7d3b075ed9b5cb9da080c52595bc7ce3524efb17fd7418919692c0b27f","git_blob_sha1":"df5ca280ec0832ca06d49d33a048dabf2ad163f1","mode":"100644"},"current_context/MATCHED_EXIT_ROOT_REVIEW.json":{"bytes":9395,"sha256":"15b03f15a8d00dfb4b950888ac28c357693717b9b0e76d9a341bb9b1dcb6cc17","git_blob_sha1":"bc7d2f6ae215f57413279cf0b9715c0bbb8e2e7d","mode":"100644"},"current_context/MATCHED_EXIT_ROOT_REVIEW_READBACK.json":{"bytes":2118,"sha256":"6efb10134db065b72e0e320c06edce5ea66e69326798e4d21236ee18054fbde7","git_blob_sha1":"720fb8252f5042586611e76dc27e7d1c113e1ddd","mode":"100644"},"current_context/FULL_PHASE_B_CHECKED_RUN.json":{"bytes":32782,"sha256":"8c682525911677492041336ac95253f323d740a5db14a74fd1c61664a66c2442","git_blob_sha1":"8ce9e3d4a771dd0d1ff534b61523e153363d5b48","mode":"100644"},"current_context/FULL_PHASE_B_CHECKED_READBACK.json":{"bytes":17453,"sha256":"0631e30729c32a8343d9bdd495aad167d1447f9fc04e6b26fb1dcead39107bb1","git_blob_sha1":"f5d5463b74f1c7c616b293101e052e34ebd01803","mode":"100644"},"reference/PRIMARY_FOUNDATION_INTERFACES.json":{"bytes":2123,"sha256":"7aeaf3148ef9d0e3791dcd60c8506594fbacb1361a0af22b25f83891a563d055","git_blob_sha1":"f531c6050c259b4ada9b62574b46111024ea0106","mode":"100644"},"PUBLIC_TYPES.json":{"bytes":341219,"sha256":"f4aa2c984b35c390ffe772984efbc1609935721707436b3324a3d441bf489c9f","git_blob_sha1":"78404eb830179bceb3dac2f7123a9c02712c83f4","mode":"100644"},"SOURCE_COMPOSITION.json":{"bytes":6316,"sha256":"4a900f8cc583c6bd9cd2d42c996e7e84e934c1e7b2d0b838189405fedf3a2fbb","git_blob_sha1":"a92e853b000ac780dbfc09aa691982d0aa994be0","mode":"100644"},"CURRENT_DEPENDENCY_BINDINGS.json":{"bytes":4836,"sha256":"b940dcc2b71c0ec59ca6d80d1eb44e82d3c08451050ffef1b609a12c412248b9","git_blob_sha1":"846872370129fe4ab76e8296b0793e30974e902f","mode":"100644"},"BOUNDED_REUSE_AND_SCOPE.json":{"bytes":968,"sha256":"098b181759766284d99948f4f702b47035e581922d2e88cc282552be5c3bc9ab","git_blob_sha1":"ffb07a283b4d5bee4356561d984dc82617318d06","mode":"100644"},"SOURCE_SCOPE.json":{"bytes":953,"sha256":"a458814ee8507b06d6686d84a5d6ed8ddecd1a2888f285b519dab203965e38fe","git_blob_sha1":"1791ba5c080b83da9415d4ff66237f2b715455f1","mode":"100644"},"README.md":{"bytes":861,"sha256":"1e52350363bb747c200c2fcd5c26e53af87e1106d69e9c9c6d1a6d8eae4114c3","git_blob_sha1":"ceb0a9cec097a9220a962be26210f0999d5f9e99","mode":"100644"},"reference/Checked/ROW_HELPER_NATIVE.json":{"bytes":31314,"sha256":"174270e856f3e652fcc98ce3ec1c9fdd54cb51a41c99b660ad5322b2f51a8f26","git_blob_sha1":"07a55e604cd2a27cf7d21878edb8eeca87c2e880","mode":"100644"}};
 const records=[];function check(name,pass){records.push({name,pass:Boolean(pass)});}
 for(const [path,pin]of Object.entries(expected))check("complete input "+path,H.canon(H.fingerprint(files[path]))===H.canon(pin));
 const gp="draft/EightSeventeenFourteenInterior.lean",ap="draft/SeventeenOneU26OneFourteenInterior.lean";
 const ga="draft/EightSeventeenFourteenInteriorAudit.lean",aa="draft/SeventeenOneU26OneFourteenInteriorAudit.lean";
 const parentG="reference/Parent/EightSeventeenFourteenMatchedReturn.lean",parentA="reference/Parent/SeventeenOneU26OneFourteenMatchedReturn.lean";
 const parentGA="reference/Parent/EightSeventeenFourteenMatchedReturnAudit.lean",parentAA="reference/Parent/SeventeenOneU26OneFourteenMatchedReturnAudit.lean";
 const named=(p,n)=>decls(files[p]).find(d=>d.name===n);
 const specs=[
 [gp,ga,"same_growing_future_head_ne_fifteen",7],
 [gp,ga,"same_low111_width_extension",25],
 [gp,ga,"same_complete_phase_b_fourteen_interior",31],
 [ap,aa,"same_u26_one_phase_b_fourteen_interior",50]];
 for(const [sp,au,n,arity]of specs){
  const d=named(sp,n),a=named(au,"literal_"+n),t=telescope(d.header),l=telescope(a.header);
  check("public arity "+n,t.args.length===arity);
  check("literal arity "+n,l.args.length===arity);
  check("literal direct endpoint "+n,a.body.includes("."+n+" "+t.args.join(" ")));
  check("explicit literal query "+n,files[au].includes("#print axioms literal_"+n));
  check("explicit source query "+n,files[sp].includes("#print axioms "+n));
 }
 for(const path of [gp,ap,ga,aa]){
  check("balanced full source "+path,balanced(files[path]));
  check("no forbidden proof bypass "+path,!/\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b/.test(files[path]));
  check("autoImplicit disabled "+path,files[path].includes("set_option autoImplicit false"));
 }
 const sourceRows=decls(files[gp]).filter(d=>d.private),oldRows=decls(files["reference/Checked/ROW_HELPER_SOURCE.lean"]);
 check("exactly three copied private declarations",sourceRows.length===3);
 for(const n of ["row_bit","row_high","row_ng"])check("exact checked private copy "+n,sourceRows.find(d=>d.name===n).block===oldRows.find(d=>d.name===n).block);
 const pg=telescope(named(parentG,"same_complete_phase_b_fourteen_return").header);
 const ng=telescope(named(gp,"same_complete_phase_b_fourteen_interior").header);
 const pgl=telescope(named(parentGA,"literal_same_complete_phase_b_fourteen_return").header);
 const ngl=telescope(named(ga,"literal_same_complete_phase_b_fourteen_interior").header);
 check("generic telescope exact",pg.telescope===ng.telescope);
 check("generic literal telescope exact",pgl.telescope===ngl.telescope);
 check("whole generic parent retained",ng.result.startsWith("("+pg.result+") ∧\n"));
 check("whole expanded generic parent retained",ngl.result.startsWith("("+pgl.result+") ∧\n"));
 const pa=telescope(named(parentA,"same_u26_one_phase_b_fourteen_return").header);
 const na=telescope(named(ap,"same_u26_one_phase_b_fourteen_interior").header);
 const pal=telescope(named(parentAA,"literal_same_u26_one_phase_b_fourteen_return").header);
 const nal=telescope(named(aa,"literal_same_u26_one_phase_b_fourteen_interior").header);
 check("actual telescope exact",pa.telescope===na.telescope);
 check("actual literal telescope exact",pal.telescope===nal.telescope);
 const pq=leadingGuardsExact(pa.result,12),nq=leadingGuardsExact(na.result,12);
 const pql=leadingGuardsExact(pal.result,12),nql=leadingGuardsExact(nal.result,12);
 check("twelve actual guards exact",pq.prefix===nq.prefix);
 check("twelve literal guards exact",pql.prefix===nql.prefix);
 check("whole actual parent retained",nq.body.startsWith("("+pq.body+") ∧\n"));
 check("whole expanded actual parent retained",nql.body.startsWith("("+pql.body+") ∧\n"));
 const late=leadingGuardsExact(strip(split(pq.body)[1]),5);
 const lateNow=leadingGuardsExact(strip(split(nq.body)[1]),5);
 check("five actual late guards exact",late.prefix===lateNow.prefix);
 for(const [oldT,newT,label]of [[pg,ng,"generic31"],[pa,na,"actual50"],[pgl,ngl,"literal31"],[pal,nal,"literal50"]]){
  for(let i=0;i<oldT.args.length;i++)check("same caller "+label+" "+i,oldT.args[i]===newT.args[i]);
 }
 const head=named(gp,"same_growing_future_head_ne_fifteen");
 check("head proof uses actual overflow identity",head.body.includes("next_column_overflow_outer q L hq.1 hg"));
 check("head proof derives C admissibility",head.body.includes("NormalizationBridge.admissible_next B (L+1) hB"));
 check("head assumption is conclusion negation",telescope(head.header).result==="q 0≠15"&&!telescope(head.header).args.includes("head"));
 const width=named(gp,"same_low111_width_extension");
 check("width proof derives U head internally",width.body.includes("rw [hPU 0 (Nat.zero_lt_succ W),pFirst,hP0] at outer"));
 check("width proof reuses same q future",width.body.includes("hQ hB hcQ hcB hcC) qHead"));
 check("width conclusion strict",telescope(width.header).result==="k+1<W");
 for(const [path,name]of [[gp,"same_complete_phase_b_fourteen_interior"],[ap,"same_u26_one_phase_b_fourteen_interior"]]){
  const b=named(path,name).body;
  check("same selected j "+name,b.includes("obtain ⟨j,witness⟩ := previous.2")&&b.includes("refine ⟨j,witness,?_⟩"));
  check("existing guarded return "+name,b.includes("(witness.2 phaseB exitFourteen).1")&&b.includes("nineReturn nextFourteen"));
  check("same predecessor width application "+name,b.includes("P U W L ((j+2)+1) hP hU hT hR hQ hB hLW hGrowP hPU hP0"));
 }
 check("internally derived actual P head",named(ap,"same_u26_one_phase_b_fourteen_interior").body.includes("have hP0 : P 0=10 := by"));
 const scope=JSON.parse(files["SOURCE_SCOPE.json"]),dep=JSON.parse(files["CURRENT_DEPENDENCY_BINDINGS.json"]);
 check("source-only qualification",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.native_acceptance===false&&scope.new_object===null);
 check("immediate parent uncompiled retained",dep.immediate_parent.status==="SOURCE_ONLY_UNCOMPILED");
 check("no new original caller premise",scope.new_public_premises===0&&dep.new_call_premises===0);
 check("no old or current native replay",dep.old_native_stages_replayed===0&&dep.current_native_stages===0);
 const failed=records.filter(r=>!r.pass);
 return {schema:1,status:failed.length?"FAIL_CURRENT_SOURCE_DATA":"PASS_CURRENT_SOURCE_DATA_ONLY",checks:records.length,failed:failed.length,records,native_executions:0,old_suite_replays:0,proof_compilation:"NOT_RUN",P196:"UNDECIDED"};
}
