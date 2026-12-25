    def scoped_endpoints(text, expected, literal=False):
        ns = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
        ends = re.findall(r"^\s*end\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
        assert len(ns) == 1 and ends == ns
        active, resolved = None, []
        for line in text.splitlines():
            begin = re.fullmatch(r"\s*namespace\s+([A-Za-z0-9_.]+)\s*", line)
            end = re.fullmatch(r"\s*end\s+([A-Za-z0-9_.]+)\s*", line)
            printed = re.fullmatch(r"\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*", line)
            if begin:
                assert active is None
                active = begin[1]
            elif end:
                assert active == end[1]
                active = None
            elif printed:
                assert active == ns[0]
                name = printed[1] if "." in printed[1] else active+"."+printed[1]
                assert name.startswith(active+".")
                assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*",name[len(active)+1:])
                resolved.append(name)
            elif re.match(r"^\s*#print\b",line):
                raise ValueError("Unsupported endpoint print")
        assert active is None and resolved == expected
        assert len(set(resolved)) == len(resolved)
        assert (len(resolved) == 0) is literal
