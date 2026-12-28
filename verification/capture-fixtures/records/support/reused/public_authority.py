def public_authority(raw):
    value=parse(raw)
    bad={"session","session_token","access_token","refresh_token","authorization",
         "password","private_key","credentials","signed_url"}
    def visit(item):
        if isinstance(item,dict):
            need(not any(str(k).lower() in bad for k in item),"Credential field in public authority")
            for v in item.values():
                visit(v)
        elif isinstance(item,list):
            for v in item:
                visit(v)
    visit(value)
