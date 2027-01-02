{ includes = [ ({ thimble, ... }: { nixos.marks = [ "file-${thimble}" ]; }) ]; }
