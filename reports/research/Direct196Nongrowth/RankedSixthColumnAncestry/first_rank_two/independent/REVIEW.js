return function review(input){
const H=new Function(input.hash_helper)(),{compact,declaration,firstConj,privatePart}=new Function(input.parser+";return {compact,declaration,firstConj,privatePart};")();
const checks=[];function ok(id,test,evidence){if(!test)throw Error(id);checks.push({id,pass:true,evidence});}
for(const [key,f]of Object.entries({...input.contexts,...input.files})){ok("pin-"+key,JSON.stringify(H.textPin(f.text))===JSON.stringify(f.pin),f.pin);}
const g=input.files.generic.text,a=input.files.actual.text,ga=input.files.genericAudit.text,aa=input.files.actualAudit.text;
const pg=input.files.parentGeneric.text,pa=input.files.parentActual.text,paa=input.files.parentActualAudit.text;
const gd=declaration(g,"theorem first_older_rank_two_constraints"),ad=declaration(a,"theorem actual196_first_older_rank_two"),gad=declaration(ga,"example"),aad=declaration(aa,"example"),pd=declaration(pa,"theorem actual196_first_older_predecessor"),pad=declaration(paa,"example");
for(const[name,d,n]of [["generic",gd,5],["actual",ad,24],["genericAudit",gad,5],["actualAudit",aad,24]])ok(name+"-arity",d.args.length===n,{args:d.args});
ok("whole-parent-conclusion",compact(firstConj(ad.result).first)===compact(pd.result),{reused_parent:input.reused_parent});
ok("whole-parent-audit",compact(firstConj(aad.result).first)===compact(pad.result),{parent_audit:input.files.parentActualAudit.pin});
ok("unchanged24-domain",compact(ad.groups.join(""))===compact(pd.groups.join("")),{args:ad.args});
ok("unchanged24-audit-domain",compact(ad.groups.join(""))===compact(aad.groups.join("")),{args:aad.args});
function list(s,name){return s.match(new RegExp("def "+name+"[^\\n]*:= (\\[[^\\n]+\\])"))[1];}
const ts=list(g,"firstEarlierPrefixes"),ps=list(g,"secondPredecessorPairs"),oldps=list(pg,"firstPredecessorPairs");
const targets=JSON.parse(ts),pairs=JSON.parse(ps.replaceAll("(","[").replaceAll(")","]")),oldPairs=JSON.parse(oldps.replaceAll("(","[").replaceAll(")","]"));
const tl="("+ts+" : List Word)",pl="("+ps+" : List (Word × Word))";
ok("generic-full-audit-domain",compact(gd.groups.join("").replaceAll("firstEarlierPrefixes",tl))===compact(gad.groups.join("")),{arity:5});
ok("generic-full-audit-result",compact(gd.result.replaceAll("secondPredecessorPairs",pl))===compact(gad.result),{pairs:18});
const branches=input.contexts["P196/Direct196Nongrowth/ElevenOlderIncomingBranches.lean"].text;
const growth=list(branches,"growthSources"),gl="("+growth+" : List Word)",opl="("+oldps+" : List (Word × Word))";
function expand(s){return s.replaceAll("ElevenOlderIncomingBranches.growthSources",gl).replaceAll("FirstOlderNongrowingPredecessor.firstPredecessorPairs",opl).replaceAll("FirstOlderRankTwoPredecessor.secondPredecessorPairs",pl);}
const redundant="("+compact(gl)+":ListWord)",auditTail=compact(firstConj(aad.result).tail);
ok("single-redundant-growth-ascription",auditTail.split(redundant).length-1===1,{normalization:"((literal : List Word) : List Word) = (literal : List Word)"});
ok("actual-added-tail-complete-audit",compact(expand(firstConj(ad.result).tail))===auditTail.replaceAll(redundant,compact(gl)),{literal_tables:3,redundant_type_ascription:1});
function enclosed(s,start){let d=0;for(let k=start;k<s.length;k++){if(s[k]==="(")d++;if(s[k]===")"&&--d===0)return{inner:s.slice(start+1,k),end:k};}throw Error("unclosed");}
function outer(s){s=s.trim();if(s[0]!=="(")return s;const x=enclosed(s,0);return x.end===s.length-1?x.inner:s;}
const pt=outer(firstConj(pd.result).tail.replace(/^∧/,"")),nt=outer(firstConj(ad.result).tail.replace(/^∧/,""));
const exists="∃ (k : Nat → Nat) (K : Nat),",po=pt.indexOf(exists),no=nt.indexOf(exists);
ok("same-j-and-complete-first-antecedent",po>=0&&no>=0&&compact(pt.slice(0,po))===compact(nt.slice(0,no)),{old_chars:po,new_chars:no});
const oldRecord=pt.slice(po+exists.length).trim(),newTail=nt.slice(no+exists.length).trim();
ok("same-complete-k-record",compact(firstConj(newTail).first)===compact(oldRecord),{record_bytes:H.textPin(oldRecord).bytes});
const rankPos=nt.indexOf("(wordPrefix (columnSum k K) 5 ≠ [6,13,18,0,9]");
const rankPart=enclosed(nt,rankPos).inner;
const expectedRank=gd.result.replaceAll("wordPrefix (nextColumns q W)","wordPrefix (columnSum k K)").replaceAll("wordPrefix q","wordPrefix (columnSum p P)").replaceAll("q 0","columnSum p P 0").replaceAll("carry q W","carry (columnSum p P) P").replaceAll("secondPredecessorPairs","FirstOlderRankTwoPredecessor.secondPredecessorPairs");
ok("entire-generic-result-on-same-p-k",rankPos>=0&&compact(rankPart)===compact(expectedRank),{same_row:"P(t-8)->K(t-7)"});
ok("accepted-private-helper-literal",privatePart(g,"source_outer_test_nongrowth")===privatePart(branches,"source_outer_test_nongrowth"),{accepted:input.contexts["P196/Direct196Nongrowth/ElevenOlderIncomingBranches.lean"].pin.git_blob});
const foundation=input.contexts["P196/Foundations/LychrelDigitSums.lean"].text;
ok("accepted-growing-outer-api",foundation.includes("(ha : Admissible L q) (hlarge : 10 ≤ q 0) : carry q L = 1"),{call:"outer_large_overflow q W ha (by omega)",exterior:15});
ok("numeric-width-api-reused",foundation.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7")&&a.includes("have ht19 : 19≤t := by omega"),{time_lower:19});
const body=a.slice(a.indexOf(" := by",a.indexOf("theorem actual196_first_older_rank_two"))+6);
for(const[label,txt]of [
["same-k-extraction","obtain ⟨k,K,hOld⟩ := hParent.2 j J hj hFirst"],
["internally-constructed-p","canonical_exists (orbit 196 (t-8)) (orbit_positive 196 (by decide) _)"],
["actual-time-edge","rw [show t-8+1=t-7 by omega]"],
["same-numeric-k","have hkStep : Canonical (step (orbit 196 (t-8))) k K := by"],
["source-room","have hP8 : 8≤P := by"],
["two-prefix-transfers","rw [hPrefixFive,hPrefixSix] at hRank"],
["complete-return","exact ⟨k,K,hOld,p,P,hp,hWidth,hP8,hPK,hRank,hFirstRefined⟩"]
])ok(label,body.includes(txt),{snippet:txt});
for(const[name,s]of [["generic",g],["actual",a],["genericAudit",ga],["actualAudit",aa]]){const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");ok(name+"-no-bypass",!(/\b(sorry|admit|native_decide)\b|(?:^|\n)\s*(axiom|unsafe)\s/m.test(code)),{native:false});}
function predecessorRows(p){
 let ng=[{q:[],low:0,high:0}];
 for(const v of p){const ns=[];for(const s of ng)for(let x=0;x<19;x++)for(let z=0;z<2;z++){
 if(Math.floor((x+z)/10)===s.high&&(x+s.low)%10+(x+z)%10===v)ns.push({q:s.q.concat(x),low:Math.floor((x+s.low)/10),high:z});
 }ng=ns;}
 const answer=ng.filter(s=>s.q[0]>0).map(s=>({q:s.q,clock:0}));
 if(p.length===0||p[0]===0||p[0]>10)return answer;
 const first=p[0]<=9?p[0]+9:9;let gr=[{q:[first],previous:first,low:Math.floor(first/10),high:1}];
 for(const v of p.slice(1)){const ns=[];for(const s of gr)for(let x=0;x<19;x++)for(let z=0;z<2;z++){
 if(Math.floor((s.previous+z)/10)===s.high&&(x+s.low)%10+(s.previous+z)%10===v)ns.push({q:s.q.concat(x),previous:x,low:Math.floor((x+s.low)/10),high:z});
 }gr=ns;}
 for(const s of gr)if([0,1].some(z=>Math.floor((s.previous+z)/10)===s.high))answer.push({q:s.q,clock:1});
 return answer;
}
const key=JSON.stringify,sorted=xs=>xs.map(key).sort(),rows=targets.flatMap(k=>predecessorRows(k).map(p=>({target:k,source:p.q,clock:p.clock})));
ok("all-twelve-parent-targets",targets.length===12&&JSON.stringify(sorted(targets))===JSON.stringify(sorted(oldPairs.map(x=>x[1]))),{targets});
ok("all-eighteen-inverse-paths",rows.length===18&&JSON.stringify(sorted(rows.map(r=>[r.target,r.source])))===JSON.stringify(sorted(pairs)),{rows});
const excluded=[[6,13,18,0,9],[6,13,18,0,14],[6,13,18,5,9]];
for(const p of excluded)ok("empty-five-"+p.join("-"),predecessorRows(p).length===0,{prefix:p});
ok("empty-six",predecessorRows([6,18,3,11,9,0]).length===0,{prefix:[6,18,3,11,9,0]});
const both=[[6,13,13,10,14],[6,13,13,15,8]];
for(const r of rows)ok("clock-"+r.target.join("-")+"-"+r.source.join("-"),
 r.clock===0?r.source[0]===3:r.source[0]===15&&both.some(p=>key(p)===key(r.target)),r);
for(const p of both)ok("both-clocks-retained-"+p.join("-"),[0,1].every(c=>rows.some(r=>key(r.target)===key(p)&&r.clock===c)),{prefix:p});
const oldSurvivors=oldPairs.filter(r=>!excluded.some(p=>key(p)===key(r[1])));
ok("exact-added-j-exclusions",oldSurvivors.every(([j])=>key(j)!=="[13,7,17,2,9]"&&key(j)!=="[13,7,17,11,18]"),{pairs:oldSurvivors});
ok("j-seven-forces-eight",oldSurvivors.every(([j])=>j[1]!==7||j[2]===8),{surviving_pair_count:oldSurvivors.length});
ok("qualified-target-table-reference",a.includes("decide (pair.2 ∈ FirstOlderRankTwoPredecessor.firstEarlierPrefixes)"),{pre_freeze_repair_retained:true});
const findings=[
{topic:"Interface",detail:"Exact original24 caller domain and entire d49 parent are preserved. Both complete new audits match public types after literal expansion."},
{topic:"SAME witnesses",detail:"The universally supplied original J/first record is unchanged. The exact parent K record, including all four sixth-carry implications and both guarded F5 alternatives, is grouped and retained before adjoining P."},
{topic:"Real predecessor",detail:"P is canonical at actual t-8; the accepted representation and canonical uniqueness APIs give SAME P->K pointwise transition and nextWidth equality. J=K>=9 gives P>=8; L>=13 implies t>=19."},
{topic:"Finite inverse",detail:"Independent complete nongrowth/growth recurrence reproduces18 paths on9 surviving targets,3 empty five-prefixes and the additional empty sixth-prefix."},
{topic:"Actual clocks",detail:"The source3 case uses the literal accepted outer test to derive nongrowth. Source15 uses accepted outer_large_overflow with10<=15. Exactly2 targets retain both clocks; remaining7 retain nongrowth."},
{topic:"J refinement",detail:"Joining the3 K exclusions with the original12 pairs excludes exactly the stated2 additional J patterns and proves J1=7 implies J2=8. It does not replace the old J record."},
{topic:"Limits",detail:"No full-word realization, orbit196 occurrence, native elaboration, object replay, axiom admission or complete P196 resolution is inferred. Parent88+9 is reused."}
];
return{schema:"p196-first-rank-two-independent-review.v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",packet:input.packet,checks_passed:checks.length,findings_count:findings.length,checks,findings,complete_inverse_rows:rows,parent_review:input.reused_parent,native:0,host:0,provider:0};
};