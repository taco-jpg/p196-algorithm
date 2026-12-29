function inspectTenOne34(input) {
 function header(s,n){const st=s.indexOf("theorem "+n),a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(st<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;if(")]}".includes(h[i]))d--;if(h[i]===":"&&d===0)return{params:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("type");}
 function arity(h){const p=split(h).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0)n+=p.slice(st,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function def(s,n){const st=s.indexOf("def "+n+" "),a=s.indexOf(": Prop :=",st)+": Prop :=".length,b=s.indexOf("\n\n",a);if(st<0||a<9||b<0)throw Error("def "+n);return s.slice(a,b).trim();}
 function examples(s){const ans=[];let p=0;while(true){const st=s.indexOf("\nexample",p);if(st<0)break;const a=st+8,m=/ :=(?: by)?\n/.exec(s.slice(a));if(!m)throw Error("audit");const b=a+m.index;ans.push(s.slice(a,b));p=b+m[0].length;}return ans;}

const un = function un(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;};
const and = function and(s){s=un(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(s[i]==="∧"&&d===0)return[s.slice(0,i),s.slice(i+1)];}throw Error("No top conjunction")};
const exists = function exists(s){s=un(s);const m=/^∃ a K e J b H,/.exec(s);if(!m)throw Error("six witness");return s.slice(m[0].length)};

  const checks = [];
  const check = (name, pass) => checks.push({name, pass: Boolean(pass)});
  const [raw,a21,a23] = input.sources;
  for (const item of input.sources) {
    const ex=examples(item.audit);
    check(item.module+": full named contracts",item.endpoints.every((n,i)=>header(item.body,n).trim()===ex[i].trim()));
    check(item.module+": full binder counts",item.endpoints.every((n,i)=>arity(header(item.body,n))===item.arities[i]));
    check(item.module+": exact audit import",item.audit.startsWith("import "+item.module+"\n"));
    check(item.module+": all principal axiom endpoints",item.endpoints.every(n=>item.audit.includes("#print axioms "+item.module+"."+n)));
    check(item.module+": no proof holes or new axioms",!(/\b(?:sorry|admit|axiom)\b/).test(item.body));
  }
  const p21=input.parents.original21,p23=input.parents.original23;
  const h21=split(header(a21.body,a21.endpoints[0])),h23=split(header(a23.body,a23.endpoints[0]));
  const old21=split(header(p21.source,p21.name)),old23=split(header(p23.source,p23.name));
  check("original21 exact input header",h21.params===old21.params);
  check("original23 exact input header",h23.params===old23.params);
  check("original21 entire literal result retained",h21.result==="\n    ("+old21.result+") ∧\n    "+input.extra21);
  check("original23 entire literal result retained",h23.result==="\n    ("+old23.result+") ∧\n    "+input.extra23);
  check("original21 expanded old audit retained",un(and(split(examples(a21.audit)[1]).result)[0])===un(split(examples(p21.audit)[1]).result));
  check("original23 expanded old audit retained",un(and(split(examples(a23.audit)[1]).result)[0])===un(split(examples(p23.audit)[1]).result));
  check("two complete audits per actual theorem",examples(a21.audit).length===2&&examples(a23.audit).length===2);
  check("21 contracts use no new D3/D4/palindrome input",!(/hD3|hD4|hpal/).test(h21.params));
  check("23 original explicit hpal retained",h23.params.includes("(hpal : Palindrome (orbit 196 (T + 1)))"));
  check("old parent defining namespace retained",a21.body.includes("open P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches"));
  let path=old21.result;for(let i=0;i<7;i++)path=and(path)[0];
  check("seven left projections recover exact fourth contract",un(path)==="TerminalFourthNineContract T L W Z p g d");
  check("SAME canonical Q witness",a21.body.includes("have hq : Admissible K q := canonical_admissible _ _ _ ha")&&a21.body.includes("let q := columnSum a K"));
  check("SAME actual supplied U and G",a21.body.includes("let u := columnSum p L")&&a21.body.includes("have hMap5 : rawG 5 = columnSum g W 5"));
  check("whole Q-to-U map and growth reused",a21.body.includes("have hMapQTyped : ∀ i, i < L → nextColumns q K i = u i := hMapQ")&&a21.body.includes("have hQGrow : carry q K = 1 := hQ.1"));
  check("derived active width without omega",a21.body.includes("Nat.le_trans (by decide : 7 ≤ 9) hRefined.2.1.2.2.1")&&a21.body.includes("have hL10 : 10 ≤ L := hRefined.2.1.2.2.2"));
  check("existing physical sixth range reused",a21.body.includes("physical_ten_one_sixth_range u L hu hL6 hcU0 hcV0 hcR0 hP"));
  check("existing growing bounds reused",raw.body.includes("exact growing_output_bounds A 0"));
  check("existing reflected-one lower bound reused",raw.body.includes("have hLower := reverse_one_fifth_lower"));
  check("existing reflected-zero triple obstruction reused",raw.body.includes("exact zero_reverse_triple_impossible"));
  check("three-case conclusion exact",input.extra21.includes("columnSum g W 5 ≠ 3 ∧ columnSum g W 5 ≠ 4"));
  check("five-case global conclusion exact",input.extra23.includes("columnSum g W 5 = 0 ∨ columnSum g W 5 = 1 ∨")&&input.extra23.includes("columnSum g W 5 = 5 ∨ columnSum g W 5 = 6 ∨ columnSum g W 5 = 10"));
  for(const item of [a21,a23]) {
    const st=item.body.indexOf("theorem "+item.endpoints[0]),proof=item.body.slice(item.body.indexOf(" := by\n",st)+7,item.body.indexOf("\n#print axioms",st));
    check(item.module+": public proof has zero omega",!(/\bomega\b/).test(proof));
  }
  return {schema:"p196-ten-one-three-four-first-v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,native_calls:0,Lean_parser_calls:0,enumeration_calls:0,qualification:"Textual contracts and source API comparison only; no compiled acceptance is asserted."};
}
