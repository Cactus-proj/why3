#@ use mach.asm.X86

.text 

.global f

f:      xorl    %rax, %rax
        leaq    -1(%rdi), %rdx
        testb   $1, %rdi          # teste la parité de n
        je      .L2
        movq    %rdi, %rax        # traite le cas impair
        movq    %rdx, %rdi
        testq   %rdx, %rdx        # et teste si n=1
        je      .L11
.L2:
#@ invariant true
        leaq    -1(%rax,%rdi,2), %rax   # procède de 2 en 2 en faisant
        subq    $2, %rdi                # s += n + n-1; n -= 2
        jne     .L2
        ret
.L11:
        ret
