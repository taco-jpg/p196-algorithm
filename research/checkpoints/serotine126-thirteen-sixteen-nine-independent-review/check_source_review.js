function reviewThirteenSixteenNine(Q,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:pass===true});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const f=Q.files,I=JSON.parse(f["AUTHOR_INPUTS.json"]),s=f["candidate/Source.lean.txt"],a=f["candidate/ImportedAudit.lean.txt"],id=Q.identity;
 const decls=t=>{const m=[...t.matchAll(/^(private )?(def|theorem|lemma|abbrev) ([A-Za-z_][A-Za-z0-9_']*)/gm)];return m.map((x,n)=>{const stop=n+1<m.length?m[n+1].index:(t.indexOf("\n#print",x.index)<0?t.length:t.indexOf("\n#print",x.index));const text=t.slice(x.index,stop).trimEnd(),end=text.indexOf(":=");return{name:x[3],private:!!x[1],text,raw:text.slice(x[0].length,end)};});};
 const ds=decls(s),pub=ds.filter(d=>!d.private),dmap=Object.fromEntries(ds.map(d=>[d.name,d]));
 const raw=pub[0].raw,ai=a.indexOf("\nexample")+8,araw=a.slice(ai,a.indexOf(":=",ai)),ep=id.endpoint;
 const args=[];let n=0;while(n<raw.length){if(raw[n]==="("){let j=n+1,depth=1;for(;j<raw.length&&depth;j++){if(raw[j]==="(")depth++;if(raw[j]===")")depth--;}const g=raw.slice(n+1,j-1);args.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));n=j;}else if(raw[n]===":")break;else n++;}
 const pinEq=(text,pin)=>{const p=H(text);return p.bytes===pin.bytes&&p.sha256===pin.sha256&&p.git_blob===pin.git_blob;};
 for(const [key,r] of Object.entries(I.records)){const p=H(r.content);add("complete record bytes "+key,p.bytes===r.bytes);add("complete record SHA256 "+key,p.sha256===r.sha256);add("complete record Git identity "+key,p.git_blob===r.git_blob&&p.git_blob===r.api_git_blob);}
 add("candidate source is authenticated author record",s===I.records.source.content);
 add("candidate audit is authenticated author record",a===I.records.audit.content);
 for(const r of Q.doc_readbacks){add("complete returned document "+r.path,pinEq(f[r.path],r)&&r.complete_read===true);const tree=r.path==="PUBLICATION_READBACK.json"?Q.origin_path_bindings.find(x=>x.key==="final_receipt").binding.entry:Q.metadata["trees/"+Q.docs_directory_binding.entry.sha].tree.find(x=>x.path===r.path);add("actual document tree binding "+r.path,!!tree&&tree.sha===r.git_blob&&tree.size===r.bytes);}
 for(const r of Q.origin_path_bindings){const b=r.binding,c=Q.metadata["commits/"+b.commit];let current=c.tree.sha,ok=c.sha===b.commit;for(const level of b.levels){const t=Q.metadata["trees/"+level.tree];ok=ok&&current===level.tree&&t.sha===level.tree&&t.truncated!==true&&t.tree.some(e=>same(e,level.entry));current=level.entry.sha;}add("complete Git path "+r.key,ok&&current===r.pin.git_blob);add("Git path byte count "+r.key,b.entry.size===r.pin.bytes);}
 const cm=c=>Q.metadata["commits/"+c],parents=c=>cm(c).parents.map(x=>x.sha);
 add("actual paired two-parent publication",same(parents(id.pair),["ba159773377bd6e888336bdfdd342469c3af0e9d","3dfbb71ace19a720ecd07a04d680f03a72e3ed8d"]));
 add("actual sole-parent documentary child",same(parents(id.docs),[id.pair]));
 add("actual sole-parent receipt child",same(parents(id.final),[id.docs]));
 add("actual final tree identity",cm(id.final).tree.sha===id.final_tree);
 for(const r of Q.compares){const q=r.result.structuredContent,count={pair:2,docs:21,final:1}[r.request.label];add("complete comparison "+r.request.label,r.result.isError!==true&&q.too_large!==true&&q.base===r.request.base&&q.head===r.request.head&&q.files.length===count&&q.files.every(x=>x.status==="added"));const expected=r.request.label==="pair"?[I.records.source.path,I.records.audit.path]:r.request.label==="docs"?Object.keys(f).filter(k=>!k.startsWith("candidate/")&&k!=="PUBLICATION_READBACK.json").map(k=>id.prefix+"/"+k):[id.prefix+"/PUBLICATION_READBACK.json"];add("exact changed paths "+r.request.label,same(q.files.map(x=>x.filename).sort(),expected.sort()));}
 add("single source import",same(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 add("sole audit import",same(a.match(/^import .+$/gm),["import "+id.module]));
 add("source namespace and closing exact",same(s.match(/^namespace .+$/gm),["namespace "+id.module])&&same(s.match(/^end .+$/gm),["end "+id.module]));
 for(const [key,t] of [["source",s],["audit",a]]){add(key+" importer names present",t.includes("\nopen DecimalDigits FoldedDecimal Lychrel196\n"));for(const v of ["autoImplicit false","Elab.async false"])add(key+" strict option "+v,t.includes("set_option "+v+"\n"));add(key+" no escape declarations",!(/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx|^#eval /m.test(t)));add(key+" exact axiom print",same(t.match(/^#print axioms .+$/gm),["#print axioms "+ep]));}
 add("audit scope established before example",a.indexOf("open DecimalDigits")<ai&&a.indexOf("set_option autoImplicit")<ai&&a.indexOf("set_option Elab.async")<ai);
 add("single public endpoint and ten declarations",ds.length===10&&pub.length===1&&id.module+"."+pub[0].name===ep);
 add("one complete imported example",(a.match(/^example\b/gm)||[]).length===1);
 add("raw source audit type exact",raw===araw);
 add("raw916 trimmed910 bytes",H(raw).bytes===916&&H(raw.trim()).bytes===910);
 add("nine mechanically extracted callers",same(args,["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
 add("direct FQN audit application",a.slice(a.indexOf(":=",ai)+2,a.indexOf("\n#print",ai)).trim()===ep+" "+args.join(" "));
 const stack=[],closing={")":"(","]":"[","}":"{"};let balanced=true;for(const c of raw){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==closing[c])balanced=false;}add("public complete delimiter balance",balanced&&stack.length===0);
 const api=JSON.parse(f["API_BINDINGS.json"]);
 for(const [k,v] of [["raw_public_types",raw],["raw_expanded_types",araw],["full_public_types",raw.trim()],["full_expanded_types",araw.trim()]])add("exact author API "+k,Object.keys(api[k]).length===1&&api[k][ep]===v);
 add("author caller count and order exact",api.public_argument_counts[ep]===9&&same(api.argument_order[ep],args));
 add("author full type equality flags",api.raw_public_and_audit_byte_identical===true&&api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const role of ["source","audit"]){const r=I.records[role],p=api[role];add(role+" current paired origin aliases",p.commit===id.pair&&r.commit===id.pair&&p.path===r.path&&p.git_blob_sha1===r.git_blob&&pinEq(r.content,p));}
 const donors=["NgCell","ng_cell","same_canonical_columns","actual_predecessor","growing_outer_at_most_ten","ng_0_0_thirteen","ng_0_1_sixteen"],A=Object.fromEntries(decls(I.records.accepted_donor.content).map(d=>[d.name,d])),P=Object.fromEntries(decls(I.records.pending_donor.content).map(d=>[d.name,d]));
 add("exact declaration partition",same(ds.map(d=>d.name),donors.concat(["ng_1_0_nine","admissible_thirteen_sixteen_nine_profile",pub[0].name])));
 add("same NgCell definition in both donor contexts",A.NgCell.text===P.NgCell.text&&A.NgCell.text===dmap.NgCell.text);
 const reuse=JSON.parse(f["REUSE_AND_DEPENDENCY_BINDINGS.json"]),assembly=JSON.parse(f["SOURCE_ASSEMBLY.json"]);
 for(let k=0;k<donors.length;k++){const name=donors[k],d=reuse.donors[k],orig=k<6?A:P;add("literal complete donor "+name,dmap[name].text===orig[name].text&&dmap[name].text===d.text);add("donor body digest "+name,pinEq(d.text,d));add("donor accepted versus pending "+name,d.native_accepted===(k<6)&&d.imported_module===false);add("donor assembly exact "+name,assembly.ordered_donors[k].text===dmap[name].text&&assembly.ordered_donors[k].name===name);}
 add("whole source assembly exact",assembly.header+assembly.ordered_donors.map(x=>x.text).join(assembly.donor_separator)+assembly.between_donors_and_new+assembly.new_declarations.map(x=>x.text).join(assembly.new_declarations_separator)+assembly.suffix===s);
 const receipt=JSON.parse(I.records.accepted_receipt.content),record=receipt.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.ThirteenSevenOneZeroObstruction");
 add("saved partial receipt retains accepted donor",receipt.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&record.status==="STANDALONE_ACCEPTED_MODULE");
 add("accepted donor exact source bytes",record.source_bytes===I.records.accepted_donor.bytes&&record.source_sha256===I.records.accepted_donor.sha256);
 add("accepted donor three exact PASS stages",record.stage_receipts.length===3&&same(record.stage_receipts.map(x=>x.name),["02-compile","02-replay","02-audit"])&&record.stage_receipts.every(x=>x.status==="PASS"));
 add("accepted publication and staged origin kept distinct",record.source_commit!==I.records.accepted_donor.commit&&reuse.accepted_donor.source.commit===I.records.accepted_donor.commit&&same(record,reuse.accepted_donor.record));
 const peer=JSON.parse(I.records.pending_peer.content);
 add("pending second16 genuine exact source",peer.reviewed_commit===I.records.pending_donor.commit&&peer.source.commit===I.records.pending_donor.commit&&pinEq(I.records.pending_donor.content,peer.source));
 add("pending second16 no native acceptance inferred",peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.native_acceptance===false&&peer.checks_failed===0&&reuse.pending_second_cell.native_acceptance===false);
 const foundation=JSON.parse(f["FOUNDATION_API_BINDINGS.json"]);
 for(const d of foundation.declarations)add("full Foundation interface "+d.name,I.records.foundation.content.includes(d.text)&&pinEq(d.text,d)&&decls(I.records.foundation.content).some(x=>x.name===d.name&&x.raw===d.raw_type));
 const cell=dmap.ng_1_0_nine.text,local=dmap.admissible_thirteen_sixteen_nine_profile.text,body=pub[0].text;
 add("new third cell retains wrap",cell.includes("(h : NgCell x 1 0 9 a b)")&&cell.includes("x = 4+5*a ∧ b = 0"));
 add("new scalar symbolic only",!(/\bdecide\b|interval_cases|fin_cases/.test(cell))&&cell.includes("exact ⟨by omega, by omega⟩"));
 add("new scalar hypotheses not unused warnings",cell.includes("⟨_hx, _ha, _hb, _hl, _hh, _he⟩"));
 add("growing branch exhausts carry bit",local.includes("carry_bounded p L ha.2.2.1 L")&&local.includes("growing_outer_at_most_ten p L ha hg"));
 for(const t of ["ng_cell p L 0 0 0 13","ng_cell p L 1 0 1 16","ng_cell p L 2 1 0 9"])add("same local cell "+t,local.includes(t));
 add("width4 reflection precedes predecessor selection",body.indexOf("rw [hi,h1,h2] at hs")<body.indexOf("actual_predecessor k W d hk hcanon hW5")&&body.includes("have hi : W-1-1 = 2"));
 add("single actual predecessor selection",(body.match(/actual_predecessor k W d/g)||[]).length===1);
 for(let k=0;k<3;k++)add("same actual emitted column "+k,body.includes("((hcols "+k+" (by omega)).trans h"+k+")"));
 add("same-width proof preserves W and L",body.includes("have hLW : L = W")&&body.includes("simpa only [nextWidth,if_pos hng] using hwidth")&&!/\bsubst\b/.test(body));
 add("width5 explicit identical-index contradiction",body.includes("have hsame : carry (columnSum r L) 2 = 0")&&body.includes("simpa only [hfive,Nat.reduceSub] using hh3")&&body.includes("have hbad : (1 : Nat) = 0 := hl2.symm.trans hsame")&&body.includes("cases hbad"));
 add("width6 actual bit at the same index",body.includes("have hcut6 : L = 6 → carry (columnSum r L) 3 = 0")&&body.includes("simpa only [hsix,Nat.reduceSub] using hh3"));
 add("actual witness is carry3",body.includes("refine ⟨hW6,r,L,carry (columnSum r L) 3,hprev,ha,hL6,hLW"));
 const fields=["Canonical (orbit 196 (k-1)) r L","Admissible L (columnSum r L)","6 ≤ L","L = W","carry (columnSum r L) L = 0","nextWidth (columnSum r L) L = W","nextColumns (columnSum r L) L i = columnSum d W i","z ≤ 1","= [6,18,4+5*z]","= [0,0,1,z]","= [0,1,0,0]","(L = 6 → z = 0)"];
 for(let k=0;k<fields.length;k++)add("public SAME witness field "+(k+1),raw.includes(fields[k]));
 add("no fourth premise or unsupported exclusion",!raw.includes("h3 :")&&!raw.includes("7 ≤ W")&&!raw.includes(": False"));
 add("public actual positive clock and W4 retained",raw.includes("(hk : 0 < k)")&&raw.includes("(hW : 4 ≤ W)"));
 add("pending future third4 continuation not used",!s.includes("ThreeNineTwoSixEighteenFourIncomingProfile.")&&JSON.parse(f["SAME_HISTORY_DERIVATION.json"]).future_composition.claimed===false);
 for(const [key,file] of [["api","API_BINDINGS.json"],["reuse","REUSE_AND_DEPENDENCY_BINDINGS.json"],["assembly","SOURCE_ASSEMBLY.json"],["history","SAME_HISTORY_DERIVATION.json"],["foundation_bindings","FOUNDATION_API_BINDINGS.json"]])add("author embedded document exact "+key,same(I[key],JSON.parse(f[file])));
 add("author earlier failed assembly retained",JSON.parse(f["CHECKER_QUALIFICATION.json"]).history.some(x=>x.checks_failed===1));
 add("author source-only authority exact",I.authority.native_acceptance===false&&I.authority.scalar_census_invocations===0&&I.authority.accepted_proof_reexecutions===0);
 add("independent operations constrained",Object.entries(Q.authority).every(([k,v])=>v===0||v===false));
 return{schema:"p196-independent-thirteen-sixteen-nine-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
