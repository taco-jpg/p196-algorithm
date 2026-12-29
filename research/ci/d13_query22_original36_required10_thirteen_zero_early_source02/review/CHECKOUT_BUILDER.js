function buildRequired10Checkout(raw,cf,base,c1,c2){
if(c1.parents.length!==1||c1.parents[0].sha!==c2.sha||c2.parents.length!==1||c2.parents[0].sha!==base.candidate_parent)throw Error("new ancestry mismatch");
const ancestors=[c1.sha,c2.sha,...base.expected_existing_ancestors];
let s=raw;const edits=[];
function change(a,b){while(s.includes(a)){let at=s.indexOf(a);edits.push({start:at,old:a,new:b});s=s.slice(0,at)+b+s.slice(at+a.length);}}
change("research/d13-query22-reviewed-remaining16-thirteen-one-source03-ci",cf.branch);
change("research/ci/d13_query22_reviewed_remaining16_thirteen_one_source03",cf.package);
change(".github/workflows/research-d13-query22-reviewed-remaining16-thirteen-one-source03-ci.yml",cf.workflow);
change("reports/research/d13-query22-reviewed-remaining16-thirteen-one-source03",cf.report_prefix);
change("--depth=46","--depth=48");
change('test "$(git rev-list --count HEAD)" = 46','test "$(git rev-list --count HEAD)" = 48');
change('test "${#P196_ACTUAL_CHAIN[@]}" = 46','test "${#P196_ACTUAL_CHAIN[@]}" = 48');
const oldBlock=base.expected_existing_ancestors.map((sha,i)=>'test "${P196_ACTUAL_CHAIN['+(i+1)+']}" = "'+sha+'"').join("\n");
const newBlock=ancestors.map((sha,i)=>'test "${P196_ACTUAL_CHAIN['+(i+1)+']}" = "'+sha+'"').join("\n");
if(!s.includes(oldBlock))throw Error("prior exact ancestry block missing");
change(oldBlock,newBlock);
return {text:s,edits,ancestors};
}