export const makeTerminalExpander = function(rows){
  return function(u,L,p,selected){
    const map={x:`(${u}) (${p})`,t:`T (${p})`,r:`R (${p})`,q:`Q (${p})`,
      eta:`carry (${u}) ((${L})-((${p})+1))`,theta:`carry T ((${L})-((${p})+1))`,phi:`carry R ((${L})-((${p})+1))`,
      ul:`carry (${u}) ((${p})+1)`,tl:`carry T ((${p})+1)`,rl:`carry R ((${p})+1)`};
    const expand=xs=>"(\n"+xs.map(s=>s.replace(/\b(x|t|r|q|eta|theta|phi|ul|tl|rl)\b/g,v=>"("+map[v]+")")).join(" ∨\n")+"\n)";
    return `(
  let T := nextColumns (${u}) (${L})
  let R := nextColumns T (${L})
  let Q := nextColumns R (${L})
  12≤(${u}) (${p}) ∧ (${u}) (${p})≤14 ∧
  ${expand(rows.all)} ∧
  (((${p})<(${selected}) ∧ ${expand(rows.strict)}) ∨
    ((${p})=(${selected}) ∧ ${expand(rows.selected)}))
)`;
  };
};
