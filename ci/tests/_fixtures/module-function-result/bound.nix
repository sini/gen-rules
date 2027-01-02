{
  nixos =
    { bobbin, ... }:
    {
      marks = [ "bound-${bobbin}" ];
    };
}
